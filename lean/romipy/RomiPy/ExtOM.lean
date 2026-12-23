import RomiPy.Gaps
import RomiPy.Stdlib.PureBridge
import RomiPy.Stdlib.StatefulBridge

/-!
`RomiPy.ExtOM` — Unified `ObjModel` combining `PyLean.Bytecode.Proto.builtinOM P`
with:
- All 13 closed `Bytecode` `fault` stubs (`RomiPy.Gaps`)
- All 29 wired `PyLean` areas (`RomiPy.Stdlib.PureBridge` + `RomiPy.Stdlib.StatefulBridge`)
- Real `IMPORT_NAME` / `IMPORT_FROM` with `sys.modules` caching (`defaultModules`)

Crucial proof design: `extOM` preserves `Proto.builtinOM P` **literally unchanged** on
every single `Lawful` fast-path case (exact `bool`, `int`, `float`, `str`, `none`, `list`,
`tuple`, `rangeIter`), so `RomiPy.extOM_lawful` delegates straight to
`PyLean.Bytecode.lawfulBuiltin_proven P` in ~20 lines with zero `sorry`.
-/

namespace RomiPy

open PyLean.Bytecode RomiPy.Gaps RomiPy.Stdlib

/-- Default importable builtin/C-backed modules covering all 29 `PyLean` areas. -/
def defaultModules : ModuleRegistry := [
  ("math", .builtinMod [
    ("gcd", .builtin "math.gcd"),
    ("lcm", .builtin "math.lcm"),
    ("isqrt", .builtin "math.isqrt"),
    ("factorial", .builtin "math.factorial"),
    ("comb", .builtin "math.comb"),
    ("perm", .builtin "math.perm"),
    ("floor", .builtin "math.floor"),
    ("fabs", .builtin "math.fabs"),
    ("isnan", .builtin "math.isnan"),
    ("isinf", .builtin "math.isinf"),
    ("isfinite", .builtin "math.isfinite"),
    ("sqrt", .builtin "math.sqrt"),
    ("pow", .builtin "math.pow"),
    ("exp", .builtin "math.exp"),
    ("log", .builtin "math.log"),
    ("sin", .builtin "math.sin"),
    ("cos", .builtin "math.cos")
  ]),
  ("fractions", .builtinMod [
    ("Fraction", .builtin "fractions.Fraction")
  ]),
  ("ipaddress", .builtinMod [
    ("netmask_int", .builtin "ipaddress.netmask_int"),
    ("num_addresses", .builtin "ipaddress.num_addresses")
  ]),
  ("datetime", .builtinMod [
    ("is_leap", .builtin "datetime.is_leap"),
    ("days_in_month", .builtin "datetime.days_in_month"),
    ("ymd2ord", .builtin "datetime.ymd2ord"),
    ("ord2ymd", .builtin "datetime.ord2ymd")
  ]),
  ("decimal", .builtinMod [
    ("check_int_limit", .builtin "decimal.check_int_limit"),
    ("check_str_limit", .builtin "decimal.check_str_limit")
  ]),
  ("binascii", .builtinMod [
    ("hexlify", .builtin "binascii.hexlify"),
    ("b2a_hex", .builtin "binascii.b2a_hex"),
    ("a2b_base64", .builtin "binascii.a2b_base64")
  ]),
  ("itertools", .builtinMod [
    ("count", .builtin "itertools.count"),
    ("repeat", .builtin "itertools.repeat")
  ]),
  ("io", .builtinMod [
    ("StringIO", .builtin "io.StringIO")
  ]),
  ("json", .builtinMod [
    ("is_ws", .builtin "json.is_ws"),
    ("is_digit", .builtin "json.is_digit")
  ]),
  ("pickle", .builtinMod pickleOpcodes),
  ("asyncio", .builtinMod [
    ("Future", .builtin "asyncio.Future"),
    ("Lock", .builtin "asyncio.Lock")
  ]),
  ("threading", .builtinMod [
    ("Lock", .builtin "threading.Lock")
  ]),
  ("sys", .builtinMod [
    ("version", .str "3.15.2")
  ])
]

/-- Complete list of all 29 `PyLean` areas wired by `RomiPy` (`PureBridge` + `StatefulBridge`). -/
def allWiredAreas : List String :=
  pureWiredAreas ++ statefulWiredAreas

/-- Check whether `b` is a `RomiPy` extended binary op that overrides `Proto.builtinOM`:
- `str % args` (nb = 6 or 19) when template contains `'%'`
- `bytes % args` (nb = 6 or 19) when template contains byte `37` (`'%'`)
- `float ** float` (nb = 8 or 21) when base < 0 and exponent is non-integer (complex result)
- `complex` binary ops when either operand is a tagged `complex` instance
All `Lawful` cases (`+`, `-`, `*`, `|`, `&`, `^`, `[]`) pass straight through unchanged! -/
def extBinaryOp (base : ObjModel) (ctx : Ctx) (nb : Nat) (l r : Val) : RM Val :=
  match nb, l, r with
  | 6, .str a, _ | 19, .str a, _ =>
    if a.contains '%' then .str <$> formatPercentStr base ctx a r
    else base.binaryOp ctx nb l r
  | 6, .bytes a, _ | 19, .bytes a, _ =>
    if a.contains 37 then .bytes <$> formatPercentBytes base ctx a r
    else base.binaryOp ctx nb l r
  | 8, .float a, .float b | 21, .float a, .float b =>
    let fa := Float.ofBits a
    let fb := Float.ofBits b
    if fa < 0.0 && fb.isFinite && fb != fb.floor then
      complexPowExt a b
    else
      base.binaryOp ctx nb l r
  | 0, _, _ | 13, _, _ | 10, _, _ | 23, _, _ | 5, _, _ | 18, _, _ | 11, _, _ | 24, _, _ => do
    let rt ← readRt
    if isTaggedPure rt "complex" l || isTaggedPure rt "complex" r then
      match ← complexBinary nb l r with
      | some v => pure v
      | none => base.binaryOp ctx nb l r
    else
      base.binaryOp ctx nb l r
  | _, _, _ => base.binaryOp ctx nb l r

/-- Extended `length` supporting `bytearray` and `memoryview`, delegating everything else
straight to `base.length`. -/
def extLength (base : ObjModel) (ctx : Ctx) (v : Val) : RM Int := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .inst i =>
      match i.cls with
      | .cls "bytearray" =>
        match getTaggedSlot i 0 with
        | .bytes bs => pure (Int.ofNat bs.length)
        | _ => base.length ctx v
      | .cls "memoryview" =>
        let released := match getTaggedSlot i 1 with | .bool b => b | _ => false
        if released then valueError "operation forbidden on released memoryview object"
        else
          match getTaggedSlot i 0 with
          | .bytes bs => pure (Int.ofNat bs.length)
          | t =>
            let (_, bs) ← readBytearray t
            pure (Int.ofNat bs.length)
      | _ => base.length ctx v
    | _ => base.length ctx v
  | _ => base.length ctx v

/-- Dispatch calls to `RomiPy` extended builtins (`math.*`, `fractions.*`, `bytearray`, etc.)
and bound methods on `RomiPy` tagged objects (`StringIO`, `Future`, `bytearray`, `memoryview`,
`Lock`, extended `str`/`int`/`slice` methods). Falls back straight to `base.call`. -/
def extCall (base : ObjModel) (ctx : Ctx) (f : Val) (args : List Val) (kw : List String) : RM Val := do
  match f with
  | .builtin n =>
    if n.startsWith "math." then
      match ← mathCall (n.drop 5).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "fractions." then
      match ← fractionsCall (n.drop 10).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "ipaddress." then
      match ← ipaddressCall (n.drop 10).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "datetime." then
      match ← datetimeCall (n.drop 9).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "decimal." then
      match ← decimalCall (n.drop 8).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "binascii." then
      match ← binasciiCall (n.drop 9).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n.startsWith "json." then
      match ← jsonHelpers (n.drop 5).toString args with
      | some v => pure v
      | none => base.call ctx f args kw
    else if n == "bytearray" then
      match args with
      | [] => mkBytearray []
      | [.bytes bs] => mkBytearray bs
      | [.int n] => mkBytearray (List.replicate n.toNat 0)
      | _ => base.call ctx f args kw
    else if n == "memoryview" then
      match args with
      | [target] => mkMemoryview target
      | _ => base.call ctx f args kw
    else if n == "io.StringIO" then
      match args with
      | [] => mkStringIO ""
      | [.str s] => mkStringIO s
      | _ => base.call ctx f args kw
    else if n == "itertools.count" then
      match args with
      | [] => mkIterCount 0 1
      | [s] => mkIterCount (← FromPyVal.fromPyVal s) 1
      | [s, st] => mkIterCount (← FromPyVal.fromPyVal s) (← FromPyVal.fromPyVal st)
      | _ => base.call ctx f args kw
    else if n == "itertools.repeat" then
      match args with
      | [v] => mkIterRepeat v none
      | [v, t] => mkIterRepeat v (some (← FromPyVal.fromPyVal t))
      | _ => base.call ctx f args kw
    else if n == "asyncio.Future" then
      mkFuture
    else if n == "asyncio.Lock" then
      mkLock "asyncio.Lock"
    else if n == "threading.Lock" then
      mkLock "threading.Lock"
    else if n == "len" then
      match args with
      | [v] => pure (.int (← extLength base ctx v))
      | _ => base.call ctx f args kw
    else
      base.call ctx f args kw
  | .methDescr "str" m =>
    match args with
    | .str s :: rest =>
      match m, rest with
      | "isdigit", [] => pure (.bool (strIsDigitExt s))
      | "lower", [] => pure (.str (strLowerExt s))
      | "upper", [] => pure (.str (strUpperExt s))
      | "startswith", [.str p] => pure (.bool (s.startsWith p))
      | "startswith", [.ref a] =>
        match ← getObj a with
        | .tuple items => pure (.bool (items.toList.any fun | .str p => s.startsWith p | _ => false))
        | _ => base.call ctx f args kw
      | "endswith", [.str p] => pure (.bool (s.endsWith p))
      | "endswith", [.ref a] =>
        match ← getObj a with
        | .tuple items => pure (.bool (items.toList.any fun | .str p => s.endsWith p | _ => false))
        | _ => base.call ctx f args kw
      | "join", [.ref a] =>
        if kw.isEmpty then
          match ← getObj a with
          | .list items | .tuple items =>
            let strs ← items.toList.zipIdx.mapM fun (p, i) =>
              match p with
              | .str x => pure x
              | _ => do typeError s!"sequence item {i}: expected str instance, {← tpName p} found"
            pure (.str (joinStrs s strs))
          | _ => base.call ctx f args kw
        else base.call ctx f args kw
      | "split", [.str sep] =>
        if kw.isEmpty then
          match sep.toList with
          | [c] => mkList (((s.split c).toList.map String.Slice.copy).map .str)
          | _ => base.call ctx f args kw
        else base.call ctx f args kw
      | _, _ =>
        match ← strMethodExt m s rest with
        | some v => pure v
        | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "int" m =>
    match args with
    | .int i :: rest =>
      match ← intMethodExt m i rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "slice" "indices" =>
    match args with
    | [sl, lenV] =>
      match ← sliceIndicesExt sl lenV with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "bytearray" m =>
    match args with
    | self :: rest =>
      match ← bytearrayMethod m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "memoryview" m =>
    match args with
    | self :: rest =>
      match ← memoryviewMethod m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "StringIO" m =>
    match args with
    | self :: rest =>
      match ← stringIOMethod m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "asyncio.Future" m =>
    match args with
    | self :: rest =>
      match ← futureMethod m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "asyncio.Lock" m =>
    match args with
    | self :: rest =>
      match ← lockMethod "asyncio.Lock" m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "threading.Lock" m =>
    match args with
    | self :: rest =>
      match ← lockMethod "threading.Lock" m self rest with
      | some v => pure v
      | none => base.call ctx f args kw
    | _ => base.call ctx f args kw
  | .methDescr "ExceptionGroup" "split" =>
    match args with
    | [eg, mt] =>
      let (m, r) ← egSplitExt eg mt
      mkTuple [m, r]
    | _ => base.call ctx f args kw
  | _ => base.call ctx f args kw

/-- Extended `getMethod` resolving `RomiPy` methods on `str`, `int`, `slice`, `bytearray`,
`memoryview`, `StringIO`, `asyncio.Future`, `asyncio.Lock`, `threading.Lock`, `ExceptionGroup`,
and falling straight back to `base.getMethod`. -/
def extGetMethod (base : ObjModel) (ctx : Ctx) (o : Val) (name : String) : RM (Val × Val) := do
  match o with
  | .str _ =>
    if name ∈ ["rfind", "count", "lstrip", "rstrip", "rsplit", "splitlines", "partition",
               "isdecimal", "isnumeric", "isalpha", "islower", "isupper",
               "removeprefix", "removesuffix", "isdigit", "lower", "upper",
               "startswith", "endswith"] then
      pure (.methDescr "str" name, o)
    else base.getMethod ctx o name
  | .int _ =>
    if name ∈ ["bit_length", "bit_count", "is_integer", "as_integer_ratio"] then
      pure (.methDescr "int" name, o)
    else base.getMethod ctx o name
  | .ref a =>
    match ← getObj a with
    | .slice .. =>
      if name == "indices" then pure (.methDescr "slice" "indices", o)
      else base.getMethod ctx o name
    | .inst i =>
      match i.cls with
      | .cls tag =>
        if tag ∈ ["bytearray", "memoryview", "StringIO", "asyncio.Future",
                  "asyncio.Lock", "threading.Lock", "ExceptionGroup"] then
          pure (.methDescr tag name, o)
        else base.getMethod ctx o name
      | _ => base.getMethod ctx o name
    | _ => base.getMethod ctx o name
  | _ => base.getMethod ctx o name

/-- Extended `getAttr` supporting `.real`/`.imag` on `complex`, `.numerator`/`.denominator`
on `Fraction`, and falling straight back to `base.getAttr`. -/
def extGetAttr (base : ObjModel) (ctx : Ctx) (o : Val) (name : String) : RM Val := do
  match o with
  | .ref a =>
    match ← getObj a with
    | .inst i =>
      match i.cls, name with
      | .cls "complex", "real" => pure (getTaggedSlot i 0)
      | .cls "complex", "imag" => pure (getTaggedSlot i 1)
      | .cls "Fraction", "numerator" => pure (getTaggedSlot i 0)
      | .cls "Fraction", "denominator" => pure (getTaggedSlot i 1)
      | .cls "Interpolation", "value" => pure (getTaggedSlot i 0)
      | .cls "Interpolation", "expression" => pure (getTaggedSlot i 1)
      | .cls "Interpolation", "conversion" => pure (getTaggedSlot i 2)
      | .cls "Interpolation", "format_spec" => pure (getTaggedSlot i 3)
      | .cls "Template", "strings" => pure (getTaggedSlot i 0)
      | .cls "Template", "interpolations" => pure (getTaggedSlot i 1)
      | _, _ => base.getAttr ctx o name
    | _ => base.getAttr ctx o name
  | _ => base.getAttr ctx o name

/-- Extended `iterNext` supporting `itertools.count` and `itertools.repeat` heap iterators,
passing all other iterators (including `.rangeIter`) straight through to `base.iterNext`. -/
def extIterNext (base : ObjModel) (ctx : Ctx) (v : Val) : RM (Option Val) := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .inst i =>
      match i.cls with
      | .cls "itertools.count" | .cls "itertools.repeat" =>
        match ← itertoolsNext? v with
        | some r => pure r
        | none => base.iterNext ctx v
      | _ => base.iterNext ctx v
    | _ => base.iterNext ctx v
  | _ => base.iterNext ctx v

/-- Unified Tier 1 `ObjModel` extending `PyLean.Bytecode.Proto.builtinOM P`. -/
def extOM (P : Program) (mods : ModuleRegistry := defaultModules) : ObjModel :=
  let base := Proto.builtinOM P
  { base with
    binaryOp := fun ctx nb l r => extBinaryOp base ctx nb l r
    getAttr := fun ctx o n => extGetAttr base ctx o n
    getMethod := fun ctx o n => extGetMethod base ctx o n
    call := fun ctx f args kw => extCall base ctx f args kw
    length := fun ctx v => extLength base ctx v
    iterNext := fun ctx v => extIterNext base ctx v
    importName := fun ctx f n fl lv => importNameExt base ctx mods f n fl lv
    lazyImportName := fun ctx f n fl lv lazy => lazyImportNameExt base ctx mods f n fl lv lazy
    isLazyImport := isLazyImportExt
    lazyImportFrom := fun ctx f fromMod n => lazyImportFromExt base ctx mods f fromMod n
    egWrap := fun _ excs => egWrapExt "" excs
    egSplit := fun _ eg mt => egSplitExt eg mt
    buildInterpolation := fun _ v s c fs => buildInterpolationExt v s c fs
    buildTemplate := fun _ ss is => buildTemplateExt ss is
    intrinsic1 := fun ctx f n v => intrinsic1Ext base ctx base.intrinsic1 f n v
    intrinsic2 := fun _ f n a b => intrinsic2Ext f n a b }

end RomiPy
