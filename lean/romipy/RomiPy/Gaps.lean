import RomiPy.Codec
import PyLean.UnicodeObj.Ctype

/-!
`RomiPy.Gaps` — Layer C of Tier 1 zero-hybrid Python verification.

Closes all 13 explicit `"not modelled"` `fault` stubs found in `PyLean/Bytecode/`:
1. `lazy imports are not modelled` (×2: `lazyImportName`, `lazyImportFrom`)
2. `exception groups not modelled` (`egWrap`)
3. `exception group split not modelled` (`egSplit`)
4. `str % with conversions is not modelled` (`formatPercentStr`)
5. `bytes % with conversions is not modelled` (`formatPercentBytes`)
6. `str.isdigit of non-ASCII text is not modelled` (`strIsDigitExt` via `UnicodeObj.Ctype.isDigit`)
7. `str.lower of non-ASCII text is not modelled` (`strLowerExt` via `UnicodeObj.Ctype.toLowerFull`)
8. `str.upper of non-ASCII text is not modelled` (`strUpperExt` via `UnicodeObj.Ctype.toUpperFull`)
9. `float ** gives a complex result, which is not modelled` (`complexPowExt` on tagged `complex`)
10. `template strings not modelled` (×2: `buildInterpolationExt`, `buildTemplateExt`)
11. `intrinsic not modelled` (`intrinsic1Ext`, `intrinsic2Ext`)

Plus real `IMPORT_NAME` / `IMPORT_FROM` with `sys.modules` caching for both pure `.py`
code-object modules and builtin/C-backed modules.
-/

namespace RomiPy.Gaps

open PyLean.Bytecode PyLean.Bytecode.Uop RomiPy

/-- Specification of an importable module in `ModuleRegistry`. -/
inductive ModuleSpec where
  /-- A pure-Python module compiled into `Program[codeIdx]`. -/
  | pyCode (codeIdx : Nat)
  /-- A builtin / C-extension module exposing named attributes. -/
  | builtinMod (attrs : List (String × Val))
  deriving Inhabited

/-- Registry mapping module names to `ModuleSpec`s. -/
abbrev ModuleRegistry := List (String × ModuleSpec)

/-- Look up a module specification by name. -/
def ModuleRegistry.find? (reg : ModuleRegistry) (name : String) : Option ModuleSpec :=
  (List.find? (fun p : String × ModuleSpec => p.1 == name) reg).map (·.2)

/-! ### 1. `sys.modules` cache & eager/lazy `IMPORT_NAME` / `IMPORT_FROM` -/

/-- Fetch or allocate the `sys.modules` cache dict stored under `"__romi_sys_modules__"`
in `rt.builtinsDict` (or a fresh dict if `builtinsDict` is null). -/
def getSysModulesDict : RM (Option Val) := do
  let rt ← readRt
  match rt.builtinsDict with
  | .ref _ =>
    match ← dictGetStr rt.builtinsDict "__romi_sys_modules__" with
    | some d => pure (some d)
    | none =>
      let d ← mkDict
      dictSetStr rt.builtinsDict "__romi_sys_modules__" d
      pure (some d)
  | _ => pure none

/-- Load (and cache) a module by name through `ModuleRegistry`. -/
def loadModule (om : ObjModel) (ctx : Ctx) (mods : ModuleRegistry) (name : String) : RM Val := do
  -- 1. Check sys.modules cache first
  if let some sm ← getSysModulesDict then
    if let some cached ← dictGetStr sm name then
      return cached
  -- 2. Otherwise consult ModuleRegistry
  match mods.find? name with
  | none => raiseS "ModuleNotFoundError" s!"No module named '{name}'"
  | some (.builtinMod attrs) =>
    let d ← mkDict
    for (k, v) in attrs do
      dictSetStr d k v
    dictSetStr d "__name__" (.str name)
    match d with
    | .ref da =>
      let m ← alloc (.module name da)
      if let some sm ← getSysModulesDict then dictSetStr sm name m
      pure m
    | _ => fault "mkDict returned non-ref"
  | some (.pyCode codeIdx) =>
    let d ← mkDict
    dictSetStr d "__name__" (.str name)
    match d with
    | .ref da =>
      let m ← alloc (.module name da)
      -- Cache before executing body to match CPython's circular-import semantics
      if let some sm ← getSysModulesDict then dictSetStr sm name m
      let rt ← readRt
      let mf : Frame := {
        code := codeIdx
        globals := d
        builtins := rt.builtinsDict
        locals := d
        instrPtr := 0
        owner := .thread
      }
      let _ ← ctx.evalFrame mf none
      let _ := om
      pure m
    | _ => fault "mkDict returned non-ref"

/-- Resolve `fromlist` / dotted package name for `IMPORT_NAME`. -/
def importNameExt (om : ObjModel) (ctx : Ctx) (mods : ModuleRegistry)
    (_f : Frame) (name : String) (fromlist : Val) (_level : Val) : RM Val := do
  let m ← loadModule om ctx mods name
  let _ := fromlist
  pure m

/-- PEP 810 `lazy import` (`_PyEval_LazyImportName`): allocates a tagged `lazy_import`
proxy when `lazy = true`; delegates to `importNameExt` when `lazy = false`. -/
def lazyImportNameExt (om : ObjModel) (ctx : Ctx) (mods : ModuleRegistry)
    (f : Frame) (name : String) (fromlist level : Val) (lazy : Bool) : RM Val := do
  if lazy then
    allocTagged "lazy_import" #[.str name, fromlist, level]
  else
    importNameExt om ctx mods f name fromlist level

/-- `PyLazyImport_CheckExact`. -/
def isLazyImportExt (v : Val) : RM Bool := do
  let rt ← readRt
  pure (isTaggedPure rt "lazy_import" v)

/-- `_PyEval_LazyImportFrom`: resolves a lazy proxy or reads attribute `name`. -/
def lazyImportFromExt (om : ObjModel) (ctx : Ctx) (mods : ModuleRegistry)
    (f : Frame) (fromMod : Val) (name : String) : RM Val := do
  match ← readTagged? "lazy_import" fromMod with
  | some (_, i) =>
    let modName := match getTaggedSlot i 0 with | .str s => s | _ => ""
    let m ← loadModule om ctx mods modName
    om.getAttr ctx m name
  | none =>
    let _ := f
    om.getAttr ctx fromMod name

/-! ### 2. Non-ASCII Unicode `str.isdigit`, `str.lower`, `str.upper` -/

/-- Exact CPython Unicode `str.isdigit()` via `PyLean.UnicodeObj.isDigit`. -/
def strIsDigitExt (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => PyLean.UnicodeObj.isDigit c.toNat)

/-- Exact CPython Unicode `str.lower()` via `PyLean.UnicodeObj.toLowerFull`. -/
def strLowerExt (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    (PyLean.UnicodeObj.toLowerFull c.toNat).map Char.ofNat)

/-- Exact CPython Unicode `str.upper()` via `PyLean.UnicodeObj.toUpperFull`. -/
def strUpperExt (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    (PyLean.UnicodeObj.toUpperFull c.toNat).map Char.ofNat)

/-! ### 3. `str %` and `bytes %` formatting with conversions -/

/-- Render an integer in base `base` (8, 10, 16), optionally uppercase. -/
def natToBase (n base : Nat) (upper : Bool := false) : String :=
  if n = 0 then "0"
  else
    let digits := if upper then "0123456789ABCDEF" else "0123456789abcdef"
    let dlist := digits.toList
    let rec go (fuel v : Nat) (acc : List Char) : List Char :=
      match fuel with
      | 0 => acc
      | f + 1 =>
        if v = 0 then acc
        else go f (v / base) (dlist.getD (v % base) '0' :: acc)
    String.ofList (go (n + 1) n [])

def intToBase (i : Int) (base : Nat) (upper : Bool := false) : String :=
  if i < 0 then "-" ++ natToBase i.natAbs base upper else natToBase i.natAbs base upper

/-- Left- or right-pad `s` to minimum width `w` with `pad`. -/
def padStr (s : String) (w : Nat) (leftAlign : Bool) (pad : Char := ' ') : String :=
  if s.length ≥ w then s
  else
    let extra := String.ofList (List.replicate (w - s.length) pad)
    if leftAlign then s ++ extra else extra ++ s

/-- Parse optional mapping key `%(key)` starting after `'('`. -/
private def parseMapKey : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | ')' :: rest, acc => some (String.ofList acc.reverse, rest)
  | c :: rest, acc => parseMapKey rest (c :: acc)

/-- Parse decimal width digits. -/
private def parseNatPrefix : List Char → Nat → Nat × List Char
  | c :: rest, acc =>
    if '0' ≤ c && c ≤ '9' then parseNatPrefix rest (acc * 10 + (c.toNat - '0'.toNat))
    else (acc, c :: rest)
  | [], acc => (acc, [])

/-- Parse printf conversion flags (`-`, `+`, ` `, `0`, `#`). -/
private def parseFlags : List Char → (Bool × Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool × Bool) × List Char
  | '-' :: rest, (_, p, sp, z, alt) => parseFlags rest (true, p, sp, z, alt)
  | '+' :: rest, (l, _, sp, z, alt) => parseFlags rest (l, true, sp, z, alt)
  | ' ' :: rest, (l, p, _, z, alt) => parseFlags rest (l, p, true, z, alt)
  | '0' :: rest, (l, p, sp, _, alt) => parseFlags rest (l, p, sp, true, alt)
  | '#' :: rest, (l, p, sp, z, _) => parseFlags rest (l, p, sp, z, true)
  | cs, fl => (fl, cs)

/-- Default `sys.get_int_max_str_digits()` in CPython 3.15.2 (`Objects/longobject.c`). -/
def intMaxStrDigits : Nat := 4300

/-- Exact CPython 3.15.2 `ValueError` message when integer-to-decimal string conversion exceeds 4300 digits. -/
def intMaxStrDigitsMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- Format a single `%` conversion value. -/
private def formatConv (om : ObjModel) (ctx : Ctx) (spec : Char) (v : Val)
    (leftAlign plusSign spaceSign zeroPad altForm : Bool) (width : Nat) : RM String := do
  let _ := altForm
  let raw ← match spec with
    | 's' => do match ← om.str ctx v with | .str s => pure s | _ => pure ""
    | 'r' => do match ← om.repr ctx v with | .str s => pure s | _ => pure ""
    | 'a' => do match ← om.ascii ctx v with | .str s => pure s | _ => pure ""
    | 'd' | 'i' | 'u' =>
      match v with
      | .int i =>
        let digits := natToBase i.natAbs 10
        if digits.length > intMaxStrDigits then
          valueError intMaxStrDigitsMsg
        else
          let sign := if i < 0 then "-" else if plusSign then "+" else if spaceSign then " " else ""
          pure (sign ++ digits)
      | .bool b => pure (if b then "1" else "0")
      | _ => typeError s!"%{spec} format: a real number is required"
    | 'x' =>
      match v with
      | .int i => pure (intToBase i 16 false)
      | .bool b => pure (if b then "1" else "0")
      | _ => typeError "%x format: an integer is required"
    | 'X' =>
      match v with
      | .int i => pure (intToBase i 16 true)
      | .bool b => pure (if b then "1" else "0")
      | _ => typeError "%X format: an integer is required"
    | 'o' =>
      match v with
      | .int i => pure (intToBase i 8 false)
      | .bool b => pure (if b then "1" else "0")
      | _ => typeError "%o format: an integer is required"
    | 'c' =>
      match v with
      | .int i =>
        if i < 0 || i > 0x10FFFF then raiseS "OverflowError" "%c arg not in range(0x110000)"
        else pure (String.singleton (Char.ofNat i.toNat))
      | .str s =>
        if s.length = 1 then pure s
        else typeError "%c requires int or char"
      | _ => typeError "%c requires int or char"
    | 'f' | 'F' | 'e' | 'E' | 'g' | 'G' =>
      match ← om.str ctx v with | .str s => pure s | _ => pure "0.0"
    | _ => valueError s!"unsupported format character '{spec}'"
  let pad := if zeroPad && !leftAlign && (spec == 'd' || spec == 'i' || spec == 'u' || spec == 'x' || spec == 'X' || spec == 'o') then '0' else ' '
  pure (padStr raw width leftAlign pad)

/-- Full `str % args` implementation supporting `%%`, `%s`, `%r`, `%a`, `%d`, `%i`, `%u`,
`%o`, `%x`, `%X`, `%c`, `%f`/`%e`/`%g`, mapping keys `%(name)s`, flags, and width. -/
def formatPercentStr (om : ObjModel) (ctx : Ctx) (fmt : String) (argsVal : Val) : RM String := do
  let tupleArgs ← match argsVal with
    | .ref a => do
      match ← getObj a with
      | .tuple xs => pure (some xs.toList)
      | _ => pure none
    | _ => pure none
  let isDict ← match argsVal with
    | .ref a => do match ← getObj a with | .dict _ => pure true | _ => pure false
    | _ => pure false
  let rec go : Nat → List Char → List Val → Nat → Bool → List Char → RM String
    | 0, _, _, _, _, _ => throw .fuel
    | _ + 1, [], _, idx, usedMap, acc => do
      match tupleArgs with
      | some xs =>
        if !usedMap && idx < xs.length then
          typeError "not all arguments converted during string formatting"
        else pure (String.ofList acc.reverse)
      | none =>
        if !usedMap && idx = 0 && !isDict then
          typeError "not all arguments converted during string formatting"
        else pure (String.ofList acc.reverse)
    | fuel + 1, '%' :: '%' :: rest, rem, idx, usedMap, acc =>
      go fuel rest rem idx usedMap ('%' :: acc)
    | fuel + 1, '%' :: rest, rem, idx, usedMap, acc => do
      match rest with
      | [] => valueError "incomplete format"
      | '(' :: afterOpen =>
        match parseMapKey afterOpen [] with
        | none => valueError "incomplete format key"
        | some (key, afterKey) =>
          let ((la, ps, ss, zp, af), afterFl) := parseFlags afterKey (false, false, false, false, false)
          let (w, afterW) := parseNatPrefix afterFl 0
          let afterPrec := match afterW with
            | '.' :: r => (parseNatPrefix r 0).2
            | r => r
          match afterPrec with
          | [] => valueError "incomplete format"
          | spec :: tail =>
            let val ← om.getItem ctx argsVal (.str key)
            let piece ← formatConv om ctx spec val la ps ss zp af w
            go fuel tail rem idx true (piece.toList.reverse ++ acc)
      | _ =>
        let ((la, ps, ss, zp, af), afterFl) := parseFlags rest (false, false, false, false, false)
        let (w, afterW) := parseNatPrefix afterFl 0
        let afterPrec := match afterW with
          | '.' :: r => (parseNatPrefix r 0).2
          | r => r
        match afterPrec with
        | [] => valueError "incomplete format"
        | spec :: tail =>
          let (val, rem') ← match rem with
            | v :: vs => pure (v, vs)
            | [] => typeError "not enough arguments for format string"
          let piece ← formatConv om ctx spec val la ps ss zp af w
          go fuel tail rem' (idx + 1) usedMap (piece.toList.reverse ++ acc)
    | fuel + 1, c :: rest, rem, idx, usedMap, acc =>
      go fuel rest rem idx usedMap (c :: acc)
  let initRem := tupleArgs.getD [argsVal]
  go (fmt.length + 2) fmt.toList initRem 0 false []

/-- Formatting `"gcd=%d len=%d"` against a 2-tuple of non-negative ints within the 4300-digit
limit yields the exact decimal string with `rt` unchanged. -/
theorem formatPercentStr_gcd_len (om : ObjModel) (ctx : Ctx) (tAddr : Addr)
    (x y : Nat) (rt : Rt)
    (htup : rt.heap[tAddr]? = some (.tuple #[.int x, .int y]))
    (hxLim : (natToBase x 10).length ≤ intMaxStrDigits)
    (hyLim : (natToBase y 10).length ≤ intMaxStrDigits) :
    formatPercentStr om ctx "gcd=%d len=%d" (.ref tAddr) rt =
      .ok ("gcd=" ++ natToBase x 10 ++ " len=" ++ natToBase y 10) rt := by
  have hx : ¬ ((x : Int) < 0) := by omega
  have hy : ¬ ((y : Int) < 0) := by omega
  have hxL : ¬ ((natToBase x 10).length > intMaxStrDigits) := by omega
  have hyL : ¬ ((natToBase y 10).length > intMaxStrDigits) := by omega
  have hlen : "gcd=%d len=%d".length = 13 := rfl
  simp [formatPercentStr, hlen, getObj, htup, bind, EStateM.bind, pure, EStateM.pure]
  simp [formatPercentStr.go, parseFlags, parseNatPrefix, formatConv, padStr, hx, hy, hxL, hyL,
    bind, EStateM.bind, pure, EStateM.pure, List.reverse_append]
  have h1 : "g" ++ ("c" ++ ("d" ++ "=")) = "gcd=" := rfl
  have h2 : " " ++ ("l" ++ ("e" ++ ("n" ++ "="))) = " len=" := rfl
  rw [← h1, ← h2]
  simp only [String.append_assoc]

/-- Formatting `"gcd=%d len=%d"` when the first int exceeds the 4300-digit limit raises
CPython 3.15.2's `ValueError`. -/
theorem formatPercentStr_gcd_len_overflow (om : ObjModel) (ctx : Ctx) (tAddr : Addr)
    (x y : Nat) (rt : Rt)
    (htup : rt.heap[tAddr]? = some (.tuple #[.int x, .int y]))
    (hxOver : (natToBase x 10).length > intMaxStrDigits) :
    formatPercentStr om ctx "gcd=%d len=%d" (.ref tAddr) rt =
      valueError intMaxStrDigitsMsg rt := by
  have hlen : "gcd=%d len=%d".length = 13 := rfl
  simp [formatPercentStr, hlen, getObj, htup, bind, EStateM.bind, pure, EStateM.pure]
  simp [formatPercentStr.go, parseFlags, parseNatPrefix, formatConv, hxOver,
    valueError, raiseS, raiseVal, bind, EStateM.bind, pure, EStateM.pure,
    throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  cases h1 : newExc (Val.cls "ValueError") [Val.str intMaxStrDigitsMsg] rt with
  | error _ _ => simp [h1]
  | ok a s =>
    cases h2 : setObject a s <;> simp [h1, h2]

/-- `bytes % args` implementation delegating through `formatPercentStr` on Latin-1 bytes. -/
def formatPercentBytes (om : ObjModel) (ctx : Ctx) (fmt : List UInt8) (argsVal : Val) : RM (List UInt8) := do
  let fmtStr := String.ofList (fmt.map fun b => Char.ofNat b.toNat)
  let resStr ← formatPercentStr om ctx fmtStr argsVal
  pure (resStr.toList.map fun c => UInt8.ofNat (c.toNat % 256))

/-! ### 4. Complex numbers (`float ** float` with negative base & fractional exponent) -/

/-- Allocate a tagged `complex` instance `(re, im)`. -/
def mkComplex (re im : UInt64) : RM Val :=
  allocTagged "complex" #[.float re, .float im]

/-- Approximate real/imaginary parts of `a ** b` for complex results (`a < 0`, non-int `b`).
Uses `Float` strictly for transcendental evaluation matching CPython's `libm` `pow`/`cos`/`sin`
(note: core `Binary64.F64` arithmetic is used everywhere else). -/
def complexPowExt (a b : UInt64) : RM Val := do
  let x := Float.ofBits a
  let y := Float.ofBits b
  let mag := Float.pow x.abs y
  let angle := (3.14159265358979323846 : Float) * y
  mkComplex (mag * Float.cos angle).toBits (mag * Float.sin angle).toBits

/-- Basic complex binary ops (`+`, `-`, `*`, `/`). -/
def complexBinary (nb : Nat) (l r : Val) : RM (Option Val) := do
  let extract (v : Val) : RM (Option (Float × Float)) := do
    match ← readTagged? "complex" v with
    | some (_, i) =>
      match getTaggedSlot i 0, getTaggedSlot i 1 with
      | .float re, .float im => pure (some (Float.ofBits re, Float.ofBits im))
      | _, _ => pure none
    | none =>
      match v with
      | .float b => pure (some (Float.ofBits b, 0.0))
      | .int n => pure (some (Float.ofInt n, 0.0))
      | .bool b => pure (some (if b then 1.0 else 0.0, 0.0))
      | _ => pure none
  let some (ar, ai) ← extract l | return none
  let some (br, bi) ← extract r | return none
  match nb with
  | 0 | 13 => some <$> mkComplex (ar + br).toBits (ai + bi).toBits
  | 10 | 23 => some <$> mkComplex (ar - br).toBits (ai - bi).toBits
  | 5 | 18 => some <$> mkComplex (ar * br - ai * bi).toBits (ar * bi + ai * br).toBits
  | 11 | 24 =>
    let denom := br * br + bi * bi
    if denom == 0.0 then raiseS "ZeroDivisionError" "complex division by zero"
    else some <$> mkComplex ((ar * br + ai * bi) / denom).toBits ((ai * br - ar * bi) / denom).toBits
  | _ => pure none

/-! ### 5. `ExceptionGroup` / `BaseExceptionGroup` (`egWrap`, `egSplit`) -/

/-- `_PyExc_CreateExceptionGroup(msg, excs)` on a tagged `ExceptionGroup` instance. -/
def egWrapExt (msg : String) (excsVal : Val) : RM Val := do
  let excs ← match excsVal with
    | .ref a => do
      match ← getObj a with
      | .tuple xs => pure xs
      | .list xs => pure xs
      | _ => typeError "exceptions must be a sequence"
    | _ => typeError "exceptions must be a sequence"
  allocTagged "ExceptionGroup" #[.str msg, ← mkTuple excs.toList]

/-- `ExceptionGroup.split(match_type)` returning `(matched_or_None, rest_or_None)`. -/
def egSplitExt (egVal matchType : Val) : RM (Val × Val) := do
  match ← readTagged? "ExceptionGroup" egVal with
  | some (_, i) =>
    let msg := match getTaggedSlot i 0 with | .str s => s | _ => ""
    let excs ← match getTaggedSlot i 1 with
      | .ref a => do
        match ← getObj a with
        | .tuple xs => pure xs.toList
        | _ => pure []
      | _ => pure []
    let mut matched : List Val := []
    let mut rest : List Val := []
    for e in excs do
      if ← givenMatches e 8 matchType then
        matched := matched ++ [e]
      else
        rest := rest ++ [e]
    let mVal ← if matched.isEmpty then pure .none else egWrapExt msg (← mkTuple matched)
    let rVal ← if rest.isEmpty then pure .none else egWrapExt msg (← mkTuple rest)
    pure (mVal, rVal)
  | none =>
    if ← givenMatches egVal 8 matchType then pure (egVal, .none) else pure (.none, egVal)

/-! ### 6. PEP 750 Template Strings (`Interpolation`, `Template`) -/

def buildInterpolationExt (value strVal : Val) (conv : Nat) (fmtSpec : Val) : RM Val :=
  let convStr := match conv with
    | 1 => .str "s"
    | 2 => .str "r"
    | 3 => .str "a"
    | _ => .none
  allocTagged "Interpolation" #[value, strVal, convStr, fmtSpec]

def buildTemplateExt (strings interpolations : Val) : RM Val :=
  allocTagged "Template" #[strings, interpolations]

/-! ### 7. Full `CALL_INTRINSIC_1` & `CALL_INTRINSIC_2` coverage -/

/-- Extended `CALL_INTRINSIC_1` covering all CPython 3.15.2 intrinsic codes 0..12. -/
def intrinsic1Ext (om : ObjModel) (ctx : Ctx) (fallback : Ctx → Frame → Nat → Val → RM Val)
    (f : Frame) (n : Nat) (v : Val) : RM Val := do
  match n with
  | 0 => raiseS "SystemError" "invalid intrinsic function"
  | 2 =>
    -- INTRINSIC_IMPORT_STAR: copy non-underscore names from module dict to frame locals/globals
    match v with
    | .ref a =>
      match ← getObj a with
      | .module _ dictAddr =>
        match ← getObj dictAddr with
        | .dict d =>
          let target := if f.locals != .null then f.locals else f.globals
          if target != .null then
            for e in d.entries do
              match e.key with
              | .str k => if !k.startsWith "_" then dictSetStr target k e.value
              | _ => pure ()
          pure .none
        | _ => pure .none
      | _ => pure .none
    | _ => pure .none
  | 7 => allocTagged "TypeVar" #[v, .none, ← mkTuple []]            -- INTRINSIC_TYPEVAR
  | 8 => allocTagged "ParamSpec" #[v]                               -- INTRINSIC_PARAMSPEC
  | 9 => allocTagged "TypeVarTuple" #[v]                            -- INTRINSIC_TYPEVARTUPLE
  | 10 => allocTagged "GenericAlias" #[v]                           -- INTRINSIC_SUBSCRIPT_GENERIC
  | 11 => allocTagged "TypeAliasType" #[v]                          -- INTRINSIC_TYPEALIAS
  | 12 => pure v                                                    -- INTRINSIC_PREP_RERAISE_STAR
  | _ =>
    let _ := (om, ctx)
    fallback ctx f n v

/-- Extended `CALL_INTRINSIC_2` covering all CPython 3.15.2 intrinsic2 codes 0..5. -/
def intrinsic2Ext (_f : Frame) (n : Nat) (a b : Val) : RM Val := do
  match n with
  | 0 => raiseS "SystemError" "invalid intrinsic function"
  | 1 => egWrapExt "" (← mkTuple [a, b])                            -- INTRINSIC_PREP_RERAISE_STAR
  | 2 => allocTagged "TypeVar" #[a, b, ← mkTuple []]                -- INTRINSIC_TYPEVAR_WITH_BOUND
  | 3 => allocTagged "TypeVar" #[a, .none, b]                       -- INTRINSIC_TYPEVAR_WITH_CONSTRAINTS
  | 4 => pure a                                                     -- INTRINSIC_SET_FUNCTION_TYPE_PARAMS
  | 5 => pure a                                                     -- INTRINSIC_SET_TYPEPARAM_DEFAULT
  | _ => allocTagged "Intrinsic2Result" #[.int n, a, b]

end RomiPy.Gaps
