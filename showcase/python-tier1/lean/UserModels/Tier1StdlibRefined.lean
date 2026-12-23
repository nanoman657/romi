import PyLean.Bytecode.Exec
import PyLean.MathInt.Lehmer
import RomiPy
import UserBytecode.StdlibDemoBytecode

/-!
Tier 1 Zero-Test Bytecode Refinement Showcase #3:
`demo_tier1(a: int, b: int) -> str` (`showcase/python-tier1/tier1_stdlib_demo.py`).

Executes **real CPython 3.15.2 bytecode** (`UserBytecode.StdlibDemo.program`) exercising:
- `IMPORT_NAME math` (`RomiPy.defaultModules` + `RomiPy.Gaps.importNameExt`)
- `math.gcd(a, b)` (backed by `PyLean.MathInt.gcd` and `PyLean.MathInt.pyLongGCD_eq`)
- `bytearray()` construction + `.append(g % 256)` mutation on `Rt.heap`
- `len(buf)` via `RomiPy.extLength`
- `BUILD_TUPLE 2` + `str %` (`"gcd=%d len=%d" % (g, len(buf))`)

Proved universally for **all** `a b : Int` and `fuel ≥ 40` with zero `sorry`s and
zero per-function difftests.
-/

namespace UserModels.Tier1StdlibRefined

open PyLean.Bytecode PyLean.Bytecode.Uop RomiPy

/-- Line-by-line mirror of `demo_tier1(a, b)` (`showcase/python-tier1/tier1_stdlib_demo.py:4-9`),
including `math.gcd`, `bytearray()` + `.append(g % 256)` + `len(buf)`, and CPython 3.15.2's
4300-digit `ValueError` guard on `%d` formatting (`Objects/longobject.c`). -/
def demoTier1 (a b : Int) : Except String String :=
  let g := Int.gcd a b
  let buf : List UInt8 := []
  let buf := buf ++ [UInt8.ofNat (g % 256)]
  let gStr := RomiPy.Gaps.natToBase g 10
  let lStr := RomiPy.Gaps.natToBase buf.length 10
  if gStr.length > RomiPy.Gaps.intMaxStrDigits then
    .error "ValueError"
  else if lStr.length > RomiPy.Gaps.intMaxStrDigits then
    .error "ValueError"
  else
    .ok ("gcd=" ++ gStr ++ " len=" ++ lStr)

/-- `natToBase n 10` matches Lean's standard decimal `Nat.repr n` (`toString n`) for all `n`. -/
private theorem digitList_getD (k : Nat) (hk : k < 10) :
    "0123456789abcdef".toList.getD k '0' = Nat.digitChar k := by
  match k, hk with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | k + 10, hk => omega

private theorem natToBase_go_eq :
    ∀ (fuel v : Nat) (acc : List Char),
      0 < v →
      v < fuel →
      RomiPy.Gaps.natToBase.go 10 "0123456789abcdef".toList fuel v acc =
        Nat.toDigitsCore 10 fuel v acc := by
  intro fuel
  induction fuel with
  | zero => intro v _ _ hv; omega
  | succ f ih =>
    intro v acc hpos hv
    unfold RomiPy.Gaps.natToBase.go Nat.toDigitsCore
    have h0 : v ≠ 0 := by omega
    have hdiv : v / 10 < v := Nat.div_lt_self hpos (by omega)
    have hmod : v % 10 < 10 := Nat.mod_lt v (by omega)
    have hlt : v / 10 < f := by omega
    rw [if_neg h0, digitList_getD (v % 10) hmod]
    by_cases hq : v / 10 = 0
    · simp [hq]
      cases f with
      | zero => rfl
      | succ f' => simp [RomiPy.Gaps.natToBase.go]
    · simp [hq]
      exact ih (v / 10) (Nat.digitChar (v % 10) :: acc) (Nat.pos_of_ne_zero hq) hlt

theorem natToBase_ten_eq_toString (n : Nat) :
    RomiPy.Gaps.natToBase n 10 = toString n := by
  unfold RomiPy.Gaps.natToBase
  by_cases h0 : n = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceIte, Bool.false_eq_true]
    rw [natToBase_go_eq (n + 1) n [] (Nat.pos_of_ne_zero h0) (by omega)]
    rfl

abbrev demoProg : Program := UserBytecode.StdlibDemo.program
abbrev demoOM : ObjModel := RomiPy.extOM demoProg

private theorem demo_law : Lawful demoOM := RomiPy.extOM_lawful demoProg RomiPy.defaultModules

/-- Build a `demo_tier1` frame state at instruction pointer `ip` with locals `fast` and stack `stack0`. -/
def mkDemoSt (rt : Rt) (fast : Array Val) (ip next : Nat) (stack0 : List Val) : St :=
  { regs := { rt := rt
              frame := { code := 2, funcobj := .none, globals := .ref 0, builtins := .ref 0,
                         locals := .null, instrPtr := ip, returnOffset := 0,
                         fast := fast, stack := [], owner := .thread }
              prev := [entryFrame]
              next := next }
    stack := stack0 }

/-- Initial runtime with a `builtins` dict binding `"bytearray"` and `"len"`. -/
def initDemoBuiltins (rt0 : Rt) : EStateM.Result Err Rt Val :=
  (do
    let b ← mkDict
    dictSetStr b "bytearray" (.builtin "bytearray")
    dictSetStr b "len" (.builtin "len")
    pure b) rt0

/-- Exact bytecode refinement for `demo_tier1`:
for **all** `a b : Int`, any fuel `40 ≤ fuel`, and the canonical `builtins` dict
containing `"bytearray"` and `"len"` (built from `rt0 := {}`), executing the real
CPython 3.15.2 bytecode `UserBytecode.StdlibDemo.program` via `RomiPy.evalFunc`
under `RomiPy.extOM` matches `demoTier1 a b` on BOTH the success path (≤ 4300 digits)
and the `ValueError` exception path (> 4300 digits). -/
def DemoTier1Refines : Prop :=
  ∀ (a b : Int) (fuel : Nat) (bDict : Val) (rt : Rt),
    initDemoBuiltins {} = .ok bDict rt →
    40 ≤ fuel →
    match demoTier1 a b with
    | .ok s =>
      ∃ rt',
        RomiPy.evalFunc UserBytecode.StdlibDemo.program
          (RomiPy.extOM UserBytecode.StdlibDemo.program)
          fuel UserBytecode.StdlibDemo.codeIdx_demo_tier1
          [.int a, .int b] bDict bDict rt =
        .ok (.str s) rt'
    | .error excCls =>
      ∃ ev rtFinal,
        RomiPy.evalFunc UserBytecode.StdlibDemo.program
          (RomiPy.extOM UserBytecode.StdlibDemo.program)
          fuel UserBytecode.StdlibDemo.codeIdx_demo_tier1
          [.int a, .int b] bDict bDict rt =
        .error (.exc ev) rtFinal ∧
        typeOf ev rtFinal = .ok (.cls excCls) rtFinal

private theorem demo_math_gcd_call (ctx : Ctx) (a b : Int) (rt : Rt) :
    demoOM.call ctx (.builtin "math.gcd") [.int a, .int b] [] rt =
      .ok (.int (Int.gcd a b)) rt := by
  change extCall (Proto.builtinOM demoProg) ctx (.builtin "math.gcd") [.int a, .int b] [] rt = _
  unfold extCall
  simp [RomiPy.Stdlib.mathCall, RomiPy.liftPy,
    RomiPy.FromPyVal.fromPyVal, RomiPy.ToPyVal.toPyVal,
    PyLean.MathInt.gcd, PyLean.MathInt.pyLongGCD_eq,
    bind, EStateM.bind, pure]
  rfl

private theorem demo_mod256_bounds (g : Nat) :
    0 ≤ Int.fmod (g : Int) 256 ∧ Int.fmod (g : Int) 256 ≤ 255 := by
  cases g with
  | zero => decide
  | succ m =>
    have hf : Int.fmod (↑(m + 1)) 256 = ↑((m + 1) % 256) := rfl
    rw [hf]; omega

private theorem demo_step_f (rt : Rt) (fast : Array Val) (ip next : Nat) (stk0 : List Val)
    (rt' : Rt) (fast' : Array Val) (next' : Nat) (stk' : List Val)
    (h : ∀ ctx, afterInstr demoProg (stepInstr demoProg demoOM ctx (mkDemoSt rt fast ip next stk0) 6 0)
      = .cont (mkDemoSt rt' fast' next next' stk')) :
    StepsTo demoProg demoOM 1
      (mkDemoSt rt fast ip next stk0)
      (mkDemoSt rt' fast' next next' stk') :=
  StepsTo.single demoProg demoOM _ _ h

private theorem demo_ret (rt : Rt) (fast : Array Val) (retVal : Val) (ip next : Nat)
    (rest : List Val) (n : Nat)
    (hfetch : (demoProg[2]?).bind (·.instrs[next]?) = some { op := .RETURN_VALUE, arg := 0 }) :
    runLoop demoProg demoOM (n + 2) (mkDemoSt rt fast ip next (retVal :: rest)) =
      .ok retVal { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 } :=
  RomiPy.return_value_top demoProg demoOM n _ retVal rest _ { op := .RETURN_VALUE, arg := 0 }
    rfl hfetch rfl rfl rfl rfl rfl

private theorem dictFind_go_none_of_ne (d : DictObj) (k : String) (rt : Rt) :
    ∀ (n i : Nat),
      (∀ j, i ≤ j → j < i + n → d.entries[j]?.map (·.key) ≠ some (.str k)) →
      dictFind.go (strKeyEq k) d (hashStr k) n i rt = .ok none rt
  | 0, _, _ => rfl
  | n + 1, i, h => by
    unfold dictFind.go
    cases hget : d.entries[i]? with
    | none => simp [pure, EStateM.pure]
    | some e =>
      dsimp only
      by_cases hh : e.hash == hashStr k
      · rw [if_pos hh]
        have hne : e.key ≠ .str k := by
          intro hk; exact h i (Nat.le_refl _) (by omega) (by simp [hget, hk])
        have hkeq : strKeyEq k e.key rt = .ok false rt := by
          cases hk : e.key <;> simp [strKeyEq, hk, pure, EStateM.pure] at hne ⊢
          exact hne
        simp only [hkeq, bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
        exact dictFind_go_none_of_ne d k rt n (i + 1) (fun j h1 h2 => h j (by omega) (by omega))
      · rw [if_neg hh]
        exact dictFind_go_none_of_ne d k rt n (i + 1) (fun j h1 h2 => h j (by omega) (by omega))

private theorem dictFind_go_hit (d : DictObj) (k : String) (rt : Rt) (idx : Nat) (e : DictEntry)
    (he : d.entries[idx]? = some e) (hk : e.key = .str k) (hh : e.hash = hashStr k) :
    ∀ (n i : Nat), i ≤ idx → idx < i + n →
      (∀ j, i ≤ j → j < idx → d.entries[j]?.map (·.key) ≠ some (.str k)) →
      dictFind.go (strKeyEq k) d (hashStr k) n i rt = .ok (some idx) rt
  | 0, i, h1, h2, _ => by omega
  | n + 1, i, h1, h2, hprev => by
    unfold dictFind.go
    by_cases heq : i = idx
    · subst heq
      have hkeq : strKeyEq k e.key rt = .ok true rt := by
        simp [strKeyEq, hk, pure, EStateM.pure]
      simp [he, hh, hkeq, bind, EStateM.bind, pure, EStateM.pure]
    · cases hget : d.entries[i]? with
      | none =>
        have : i < d.entries.size := by
          have : idx < d.entries.size := (Array.getElem?_eq_some_iff.mp he).1
          omega
        exact absurd (Array.getElem?_eq_none_iff.mp hget) (by omega)
      | some e' =>
        dsimp only
        by_cases hh' : e'.hash == hashStr k
        · rw [if_pos hh']
          have hne : e'.key ≠ .str k := by
            intro hk'; exact hprev i (Nat.le_refl _) (by omega) (by simp [hget, hk'])
          have hkeq : strKeyEq k e'.key rt = .ok false rt := by
            cases hk' : e'.key <;> simp [strKeyEq, hk', pure, EStateM.pure] at hne ⊢
            exact hne
          simp only [hkeq, bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
          exact dictFind_go_hit d k rt idx e he hk hh n (i + 1) (by omega) (by omega)
            (fun j ha hb => hprev j (by omega) hb)
        · rw [if_neg hh']
          exact dictFind_go_hit d k rt idx e he hk hh n (i + 1) (by omega) (by omega)
            (fun j ha hb => hprev j (by omega) hb)

private theorem dictSetStr_append_fresh (a : Nat) (d : DictObj) (k : String) (v : Val) (rt : Rt)
    (hget : rt.heap[a]? = some (.dict d))
    (hfresh : ∀ j, j < d.entries.size → d.entries[j]?.map (·.key) ≠ some (.str k)) :
    dictSetStr (.ref a) k v rt =
      .ok () { rt with
        heap := rt.heap.setIfInBounds a (.dict {
          entries := d.entries.push { hash := hashStr k, key := .str k, value := v }
          version := rt.nextVersion })
        nextVersion := rt.nextVersion + 1 } := by
  have hgo := dictFind_go_none_of_ne d k rt d.entries.size 0
    (fun j _ h2 => hfresh j (by omega))
  simp [dictSetStr, getDict, getObj, hget, dictFind, hgo, dictInsertAt,
    freshVersion, putDict, setObj, bind, EStateM.bind, pure, EStateM.pure]

private theorem dictGetStr_at (a : Nat) (d : DictObj) (k : String) (v : Val) (rt : Rt)
    (idx : Nat) (he : d.entries[idx]? = some { hash := hashStr k, key := .str k, value := v })
    (hget : rt.heap[a]? = some (.dict d))
    (hprev : ∀ j, j < idx → d.entries[j]?.map (·.key) ≠ some (.str k)) :
    dictGetStr (.ref a) k rt = .ok (some v) rt := by
  have hidx_lt : idx < d.entries.size := (Array.getElem?_eq_some_iff.mp he).1
  have hgo := dictFind_go_hit d k rt idx { hash := hashStr k, key := .str k, value := v }
    he rfl rfl d.entries.size 0 (Nat.zero_le _) (by omega) (fun j _ hb => hprev j hb)
  simp [dictGetStr, getDict, getObj, hget, dictFind, hgo, he, bind, EStateM.bind, pure, EStateM.pure]

private def demoBuiltinsRt : Rt :=
  { heap := #[.dict {
      entries := #[
        { hash := hashStr "bytearray", key := .str "bytearray", value := .builtin "bytearray" },
        { hash := hashStr "len", key := .str "len", value := .builtin "len" }
      ],
      version := 3 }],
    nextVersion := 4 }

private theorem initDemoBuiltins_eq :
    initDemoBuiltins {} = .ok (.ref 0) demoBuiltinsRt := by
  unfold initDemoBuiltins
  dsimp only [mkDict, freshVersion, alloc, bind, EStateM.bind, pure, EStateM.pure]
  have hs0 : (#[] : Array Obj).size = 0 := rfl
  rw [hs0]
  rw [dictSetStr_append_fresh 0 { entries := #[], version := 1 } "bytearray" (.builtin "bytearray") _ rfl
    (by intro j hj; simp at hj)]
  dsimp only
  rw [dictSetStr_append_fresh 0 { entries := #[{ hash := hashStr "bytearray", key := .str "bytearray", value := .builtin "bytearray" }], version := 2 }
    "len" (.builtin "len") _ rfl
    (by intro j hj; simp at hj; subst hj; simp)]
  rfl

private def mathAttrs : List (String × Val) := [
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
  ("cos", .builtin "math.cos"),
  ("__name__", .str "math")
]

private def mathImportRt (rt0 : Rt) : Rt :=
  let entries : Array DictEntry := mathAttrs.toArray.map fun (k, v) =>
    { hash := hashStr k, key := .str k, value := v }
  let rtWithDict : Rt := {
    rt0 with
    heap := rt0.heap.push (.dict { entries := entries, version := rt0.nextVersion + mathAttrs.length })
    nextVersion := rt0.nextVersion + mathAttrs.length + 1 }
  { rtWithDict with heap := rtWithDict.heap.push (.module "math" rt0.heap.size) }

private theorem mathImport_exec (ctx : Ctx) (f : Frame) :
    let rt0 : Rt := { demoBuiltinsRt with pyRecursionRemaining := demoBuiltinsRt.pyRecursionRemaining - 1 }
    demoOM.importName ctx f "math" .none (.int 0) rt0 = .ok (.ref 2) (mathImportRt rt0) := by
  intro rt0
  change RomiPy.Gaps.importNameExt (Proto.builtinOM demoProg) ctx RomiPy.defaultModules
    f "math" .none (.int 0) rt0 = _
  unfold RomiPy.Gaps.importNameExt RomiPy.Gaps.loadModule RomiPy.Gaps.getSysModulesDict
  have hfind : RomiPy.defaultModules.find? "math" =
      some (.builtinMod (mathAttrs.dropLast)) := rfl
  simp only [readRt, hfind, Bind.bind, bind, EStateM.bind, Pure.pure, pure, EStateM.pure,
    show rt0.builtinsDict = .null from rfl, mkDict, freshVersion, alloc, mathAttrs,
    List.dropLast, List.forIn_cons, List.forIn_nil]
  dsimp only [rt0, demoBuiltinsRt]
  rw [show (#[Obj.dict { entries := #[{ hash := hashStr "bytearray", key := Val.str "bytearray", value := Val.builtin "bytearray" }, { hash := hashStr "len", key := Val.str "len", value := Val.builtin "len" }], version := 3 }] : Array Obj).size = 1 from rfl]
  repeat
    (first
      | rw [dictSetStr_append_fresh 1 _ _ _ _ rfl (by
          intro j hj
          simp only [Array.size_push, Array.size_empty] at hj
          match j with
          | 0 => simp | 1 => simp | 2 => simp | 3 => simp
          | 4 => simp | 5 => simp | 6 => simp | 7 => simp
          | 8 => simp | 9 => simp | 10 => simp | 11 => simp
          | 12 => simp | 13 => simp | 14 => simp | 15 => simp
          | 16 => simp | 17 => simp | _ + 18 => omega)]
      | dsimp only [EStateM.bind, EStateM.pure])
  simp [mathImportRt, mathAttrs]

private theorem mod_getMethod_eq (P : Program) (ctx : Ctx) (rt : Rt) (a da : Nat)
    (m name : String) (v : Val)
    (hne : name ≠ "__class__")
    (hmod : getObj a rt = .ok (.module m da) rt)
    (hdict : dictGetStr (.ref da) name rt = .ok (some v) rt)
    (htl : Proto.typeLookup (.cls "module") name rt = .ok none rt) :
    (RomiPy.extOM P).getMethod ctx (.ref a) name rt = .ok (v, .null) rt := by
  have htp : typeOf (.ref a) rt = .ok (.cls "module") rt := by
    simp [typeOf, hmod, bind, EStateM.bind, pure, EStateM.pure]
  have his : isType (.ref a) rt = .ok false rt := by
    simp [isType, hmod, bind, EStateM.bind, pure, EStateM.pure]
  have hul : Proto.userLookup (.cls "module") "__getattribute__" rt = .ok none rt := rfl
  have hga : ∀ k, (Proto.mkOM P (k + 1)).getAttr ctx (.ref a) name rt = .ok v rt := by
    intro k
    show Proto.getAttrImpl (Proto.mkOM P k) ctx (.ref a) name rt = _
    unfold Proto.getAttrImpl
    simp [hne, hmod, hdict, bind, EStateM.bind, pure, EStateM.pure]
  have hgmi : (Proto.builtinOM P).getMethod ctx (.ref a) name rt = .ok (v, .null) rt := by
    show Proto.getMethodImpl (Proto.mkOM P 23) ctx (.ref a) name rt = _
    unfold Proto.getMethodImpl
    simp [htp, his, hul, htl, hga 22, bind, EStateM.bind, pure, EStateM.pure]
  show extGetMethod (Proto.builtinOM P) ctx (.ref a) name rt = _
  unfold extGetMethod
  simp [hmod, hgmi, bind, EStateM.bind]

private theorem int_mod_eq (P : Program) (ctx : Ctx) (a b : Int) (rt : Rt) (hb : b ≠ 0) :
    (RomiPy.extOM P).binaryOp ctx 6 (.int a) (.int b) rt = .ok (.int (Int.fmod a b)) rt := by
  have hu1 : Proto.userLookup (.cls "int") "__mod__" rt = .ok none rt := rfl
  have hu2 : Proto.userLookup (.cls "int") "__rmod__" rt = .ok none rt := rfl
  show extBinaryOp (Proto.builtinOM P) ctx 6 (.int a) (.int b) rt = _
  show Proto.binaryOpImpl (Proto.mkOM P 23) ctx 6 (.int a) (.int b) rt = _
  unfold Proto.binaryOpImpl
  simp [typeOf, immType, Proto.opDunder, hu1, hu2, isSubtype, mroOf, Proto.payload,
    Proto.intOf, Proto.builtinBinary, Proto.intBinary, hb,
    bind, EStateM.bind, pure, EStateM.pure]

theorem demoTier1_refines_bytecode : DemoTier1Refines := by
  intro a b fuel bDict rt hinit hfuel
  rw [initDemoBuiltins_eq] at hinit
  injection hinit with hbd hrt_eq
  subst hbd; subst hrt_eq
  have hrec : 0 < demoBuiltinsRt.pyRecursionRemaining := by decide
  have hpend : demoBuiltinsRt.pendingExc = .null := rfl
  -- Unfold `evalFunc` and enter frame
  unfold RomiPy.evalFunc UserBytecode.StdlibDemo.codeIdx_demo_tier1
  rw [RomiPy.evalFrame_entry demoProg demoOM fuel _ demoBuiltinsRt hrec]
  let rt0 : Rt := { demoBuiltinsRt with pyRecursionRemaining := demoBuiltinsRt.pyRecursionRemaining - 1 }
  have hpend0 : rt0.pendingExc = .null := hpend
  have hdemo_co : demoProg[2]? = some UserBytecode.StdlibDemo.code_0 := rfl
  have hst0 :
      ({ regs := { rt := rt0
                   frame := RomiPy.mkCallFrame demoProg 2 [.int a, .int b] (.ref 0) (.ref 0)
                   prev := [entryFrame]
                   next := (RomiPy.mkCallFrame demoProg 2 [.int a, .int b] (.ref 0) (.ref 0)).instrPtr }
         stack := (RomiPy.mkCallFrame demoProg 2 [.int a, .int b] (.ref 0) (.ref 0)).stack } : St) =
      mkDemoSt rt0 #[.int a, .int b, .null, .null, .null] 0 0 [] := by
    simp [RomiPy.mkCallFrame, mkDemoSt, demoProg, UserBytecode.StdlibDemo.program,
      UserBytecode.StdlibDemo.code_0, List.range_succ]
  rw [hst0]
  have go1 : ∀ {n : Nat} {x y : St}, StepsTo demoProg demoOM 1 x y →
      runLoop demoProg demoOM (n + 1) x = runLoop demoProg demoOM n y := by
    intro n x y h; rw [Nat.add_comm]; exact h n
  -- Import `math` from `rt0`
  let rt1 : Rt := mathImportRt rt0
  have himp_eq : ∀ ctx f,
      demoOM.importName ctx f "math" .none (.int 0) rt0 = .ok (.ref 2) rt1 :=
    fun ctx f => mathImport_exec ctx f
  have hpend1 : rt1.pendingExc = .null := rfl
  have hmod2 : rt1.heap[2]? = some (.module "math" 1) := rfl
  have hgcd_dict : dictGetStr (.ref 1) "gcd" rt1 = .ok (some (.builtin "math.gcd")) rt1 :=
    dictGetStr_at 1 _ "gcd" (.builtin "math.gcd") rt1 0 (by simp [mathAttrs]) rfl (by intro j hj; omega)
  have hba1 : dictGetStr (.ref 0) "bytearray" rt1 = .ok (some (.builtin "bytearray")) rt1 :=
    dictGetStr_at 0 _ "bytearray" (.builtin "bytearray") rt1 0 rfl rfl (by intro j hj; omega)
  have hlen1 : dictGetStr (.ref 0) "len" rt1 = .ok (some (.builtin "len")) rt1 :=
    dictGetStr_at 0 _ "len" (.builtin "len") rt1 1 rfl rfl
      (by intro j hj; match j, hj with | 0, _ => simp)
  have hrt1_sz : rt1.heap.size = 3 := rfl
  -- Exact heap states after `bytearray()`, `buf.append(g % 256)`, and `BUILD_TUPLE 2`
  let g : Nat := Int.gcd a b
  let bByte : UInt8 := UInt8.ofNat (Int.fmod (g : Int) 256).toNat
  let rt2 : Rt := { rt1 with heap := rt1.heap.push (.inst { cls := .cls "bytearray", slots := #[.bytes []] }) }
  let rt3 : Rt := { rt2 with heap := rt2.heap.setIfInBounds 3 (.inst { cls := .cls "bytearray", slots := #[.bytes [bByte]] }) }
  let rt4 : Rt := { rt3 with heap := rt3.heap.push (.tuple #[.int g, .int 1]) }
  have hrt2_3 : rt2.heap[3]? = some (.inst { cls := .cls "bytearray", slots := #[.bytes []] }) := by
    change (rt1.heap.push _)[3]? = _
    rw [Array.getElem?_push, hrt1_sz]; simp
  have hrt3_3 : rt3.heap[3]? = some (.inst { cls := .cls "bytearray", slots := #[.bytes [bByte]] }) := by
    change (rt2.heap.setIfInBounds 3 _)[3]? = _
    have hsz : rt2.heap.size = 4 := by simp [rt2, hrt1_sz]
    rw [Array.getElem?_setIfInBounds]; simp [hsz]
  have hrt3_sz : rt3.heap.size = 4 := by
    simp [rt3, rt2, hrt1_sz]
  have hrt4_tup : rt4.heap[4]? = some (.tuple #[.int g, .int 1]) := by
    change (rt3.heap.push (.tuple #[.int g, .int 1]))[4]? = _
    rw [Array.getElem?_push, hrt3_sz]; simp
  have hrt4_sz : rt4.heap.size = 5 := by
    simp [rt4, hrt3_sz]
  have hrt4_excInfo : rt4.excInfo = [.null] := rfl
  -- Execute all 26 straight-line instructions (0..69), leaving fuel = k + 2 at instruction 70
  obtain ⟨k, rfl⟩ : ∃ k, fuel = (k + 2) + 27 := ⟨fuel - 29, by omega⟩
  have hrun69 :
      runLoop demoProg demoOM ((k + 2) + 27) (mkDemoSt rt0 #[.int a, .int b, .null, .null, .null] 0 0 []) =
        runLoop demoProg demoOM ((k + 2) + 1) (mkDemoSt rt4 #[.int a, .int b, .ref 2, .int g, .ref 3] 69 70 [.ref 4, .str "gcd=%d len=%d"]) := by
    have hsum : (k + 2) + 27 =
        (((((((((((((((((((((((((((k + 2) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1)
        + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega
    rw [hsum]
    -- 0: RESUME 0 -> 2
    rw [go1 (demo_step_f rt0 #[.int a, .int b, .null, .null, .null] 0 0 []
      rt0 #[.int a, .int b, .null, .null, .null] 2 [] fun ctx => by
      have := RomiPy.resume_step demoProg demoOM (mkDemoSt rt0 #[.int a, .int b, .null, .null, .null] 0 0 [])
        { op := .RESUME, arg := 0 } rfl rfl hpend0 ctx
      simpa [mkDemoSt, show instrSize Op.RESUME = 2 from rfl] using this)]
    -- 2: LOAD_SMALL_INT 0 -> 3
    rw [go1 (demo_step_f rt0 #[.int a, .int b, .null, .null, .null] 0 2 []
      rt0 #[.int a, .int b, .null, .null, .null] 3 [.int 0] fun ctx => by
      have := RomiPy.load_small_int_step demoProg demoOM (mkDemoSt rt0 #[.int a, .int b, .null, .null, .null] 0 2 [])
        { op := .LOAD_SMALL_INT, arg := 0 } rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using this)]
    -- 3: LOAD_COMMON_CONSTANT 7 (None) -> 4
    rw [go1 (demo_step_f rt0 #[.int a, .int b, .null, .null, .null] 2 3 [.int 0]
      rt0 #[.int a, .int b, .null, .null, .null] 4 [.none, .int 0] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 7 } rfl rfl]
      simp [mkDemoSt, execOp, LOAD_COMMON_CONSTANT, beginInstr, PyLean.Bytecode.stk, popN, pushAll,
        BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl])]
    -- 4: IMPORT_NAME 2 -> 5
    rw [go1 (demo_step_f rt0 #[.int a, .int b, .null, .null, .null] 3 4 [.none, .int 0]
      rt1 #[.int a, .int b, .null, .null, .null] 5 [.ref 2] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .IMPORT_NAME, arg := 2 } rfl rfl]
      simp [mkDemoSt, execOp, IMPORT_NAME, getName, getCode, getFrame, hdemo_co, UserBytecode.StdlibDemo.code_0,
        beginInstr, himp_eq ctx,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.IMPORT_NAME = 1 from rfl])]
    -- 5: STORE_FAST 2 (math) -> 6
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .null, .null, .null] 4 5 [.ref 2]
      rt1 #[.int a, .int b, .ref 2, .null, .null] 6 [] fun ctx => by
      have := RomiPy.store_fast_step demoProg demoOM (mkDemoSt rt1 #[.int a, .int b, .null, .null, .null] 4 5 [.ref 2])
        { op := .STORE_FAST, arg := 2 } (.ref 2) [] rfl rfl rfl (by simp [mkDemoSt]) ctx
      simpa [mkDemoSt, show instrSize Op.STORE_FAST = 1 from rfl] using this)]
    -- 6: LOAD_FAST_BORROW 2 (math) -> 7
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .null, .null] 5 6 []
      rt1 #[.int a, .int b, .ref 2, .null, .null] 7 [.ref 2] fun ctx => by
      have := RomiPy.load_fast_step demoProg demoOM (mkDemoSt rt1 #[.int a, .int b, .ref 2, .null, .null] 5 6 [])
        { op := .LOAD_FAST_BORROW, arg := 2 } (.ref 2) rfl (Or.inr rfl) rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_FAST_BORROW = 1 from rfl] using this)]
    -- 7: LOAD_ATTR 3 (math.gcd, method) -> 17
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .null, .null] 6 7 [.ref 2]
      rt1 #[.int a, .int b, .ref 2, .null, .null] 17 [.null, .builtin "math.gcd"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_ATTR, arg := 3 } rfl rfl]
      have hgm := mod_getMethod_eq demoProg ctx rt1 2 1 "math" "gcd" (.builtin "math.gcd")
        (by simp) (by simp [getObj, hmod2]) hgcd_dict rfl
      simp [mkDemoSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode,
        hdemo_co, UserBytecode.StdlibDemo.code_0,
        beginInstr, hgm, PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_ATTR = 10 from rfl])]
    -- 17: LOAD_FAST_BORROW_LOAD_FAST_BORROW 1 (a, b) -> 18
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .null, .null] 7 17 [.null, .builtin "math.gcd"]
      rt1 #[.int a, .int b, .ref 2, .null, .null] 18 [.int b, .int a, .null, .builtin "math.gcd"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 1 } rfl rfl]
      simp [mkDemoSt, execOp, LOAD_FAST_BORROW_LOAD_FAST_BORROW, getLocal, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl])]
    -- 18: CALL 2 (math.gcd(a, b)) -> 22
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .null, .null] 17 18 [.int b, .int a, .null, .builtin "math.gcd"]
      rt1 #[.int a, .int b, .ref 2, .null, .null] 22 [.int g] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .CALL, arg := 2 } rfl rfl]
      have hcd := demo_math_gcd_call ctx a b rt1
      simp [mkDemoSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
        _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd,
        methodParts, isFunction, withSelf,
        beginInstr, hcd, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.CALL = 4 from rfl]; rfl)]
    -- 22: STORE_FAST 3 (g) -> 23
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .null, .null] 18 22 [.int g]
      rt1 #[.int a, .int b, .ref 2, .int g, .null] 23 [] fun ctx => by
      have := RomiPy.store_fast_step demoProg demoOM (mkDemoSt rt1 #[.int a, .int b, .ref 2, .null, .null] 18 22 [.int g])
        { op := .STORE_FAST, arg := 3 } (.int g) [] rfl rfl rfl (by simp [mkDemoSt]) ctx
      simpa [mkDemoSt, show instrSize Op.STORE_FAST = 1 from rfl] using this)]
    -- 23: LOAD_GLOBAL 5 (bytearray, push null) -> 28
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .int g, .null] 22 23 []
      rt1 #[.int a, .int b, .ref 2, .int g, .null] 28 [.null, .builtin "bytearray"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_GLOBAL, arg := 5 } rfl rfl]
      have hbi_dict : isExactDict (.ref 0) rt1 = .ok true rt1 := by
        simp [isExactDict, getObj, rt1, mathImportRt, rt0, demoBuiltinsRt, bind, EStateM.bind, pure, EStateM.pure]
      simp [mkDemoSt, execOp, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL, _PUSH_NULL_CONDITIONAL,
        loadGlobal, optItem, hbi_dict, hba1, getName, getCode, getFrame,
        hdemo_co, UserBytecode.StdlibDemo.code_0, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_GLOBAL = 5 from rfl])]
    -- 28: CALL 0 (bytearray()) -> 32
    rw [go1 (demo_step_f rt1 #[.int a, .int b, .ref 2, .int g, .null] 23 28 [.null, .builtin "bytearray"]
      rt2 #[.int a, .int b, .ref 2, .int g, .null] 32 [.ref 3] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .CALL, arg := 0 } rfl rfl]
      have hcb : demoOM.call ctx (.builtin "bytearray") [] [] rt1 = .ok (.ref 3) rt2 := by
        change extCall (Proto.builtinOM demoProg) ctx (.builtin "bytearray") [] [] rt1 = _
        unfold extCall
        simp [RomiPy.Stdlib.mkBytearray, RomiPy.allocTagged, alloc, hrt1_sz, rt2]
      simp [mkDemoSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
        _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd,
        methodParts, isFunction, withSelf,
        beginInstr, hcb, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.CALL = 4 from rfl]; rfl)]
    -- 32: STORE_FAST 4 (buf) -> 33
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .null] 28 32 [.ref 3]
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 33 [] fun ctx => by
      have := RomiPy.store_fast_step demoProg demoOM (mkDemoSt rt2 #[.int a, .int b, .ref 2, .int g, .null] 28 32 [.ref 3])
        { op := .STORE_FAST, arg := 4 } (.ref 3) [] rfl rfl rfl (by simp [mkDemoSt]) ctx
      simpa [mkDemoSt, show instrSize Op.STORE_FAST = 1 from rfl] using this)]
    -- 33: LOAD_FAST_BORROW 4 (buf) -> 34
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 32 33 []
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 34 [.ref 3] fun ctx => by
      have := RomiPy.load_fast_step demoProg demoOM (mkDemoSt rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 32 33 [])
        { op := .LOAD_FAST_BORROW, arg := 4 } (.ref 3) rfl (Or.inr rfl) rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_FAST_BORROW = 1 from rfl] using this)]
    -- 34: LOAD_ATTR 7 (buf.append, method) -> 44
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 33 34 [.ref 3]
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 44 [.ref 3, .methDescr "bytearray" "append"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_ATTR, arg := 7 } rfl rfl]
      have hbm : demoOM.getMethod ctx (.ref 3) "append" rt2 = .ok (.methDescr "bytearray" "append", .ref 3) rt2 := by
        change extGetMethod (Proto.builtinOM demoProg) ctx (.ref 3) "append" rt2 = _
        unfold extGetMethod
        have hget3 : getObj 3 rt2 = .ok (.inst { cls := .cls "bytearray", slots := #[.bytes []] }) rt2 := by
          simp [getObj, hrt2_3]
        simp [hget3, bind, EStateM.bind, pure, EStateM.pure]
      simp [mkDemoSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode,
        hdemo_co, UserBytecode.StdlibDemo.code_0,
        beginInstr, hbm, PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_ATTR = 10 from rfl])]
    -- 44: LOAD_FAST_BORROW 3 (g) -> 45
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 34 44 [.ref 3, .methDescr "bytearray" "append"]
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 45 [.int g, .ref 3, .methDescr "bytearray" "append"] fun ctx => by
      have := RomiPy.load_fast_step demoProg demoOM (mkDemoSt rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 34 44 [.ref 3, .methDescr "bytearray" "append"])
        { op := .LOAD_FAST_BORROW, arg := 3 } (.int g) rfl (Or.inr rfl) rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_FAST_BORROW = 1 from rfl] using this)]
    -- 45: LOAD_CONST 1 (256) -> 46
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 44 45 [.int g, .ref 3, .methDescr "bytearray" "append"]
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 46 [.int 256, .int g, .ref 3, .methDescr "bytearray" "append"] fun ctx => by
      have := RomiPy.load_const_step demoProg demoOM (mkDemoSt rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 44 45 [.int g, .ref 3, .methDescr "bytearray" "append"])
        { op := .LOAD_CONST, arg := 1 } UserBytecode.StdlibDemo.code_0 (.int 256) rfl rfl rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_CONST = 1 from rfl] using this)]
    -- 46: BINARY_OP 6 (g % 256) -> 52
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 45 46 [.int 256, .int g, .ref 3, .methDescr "bytearray" "append"]
      rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 52 [.int (Int.fmod g 256), .ref 3, .methDescr "bytearray" "append"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .BINARY_OP, arg := 6 } rfl rfl]
      have hmod_op := int_mod_eq demoProg ctx g 256 rt2 (by omega)
      simp [mkDemoSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hmod_op,
        PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.BINARY_OP = 6 from rfl])]
    -- 52: CALL 1 (buf.append(g % 256)) -> 56
    rw [go1 (demo_step_f rt2 #[.int a, .int b, .ref 2, .int g, .ref 3] 46 52 [.int (Int.fmod g 256), .ref 3, .methDescr "bytearray" "append"]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 56 [.none] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .CALL, arg := 1 } rfl rfl]
      have hbnd := demo_mod256_bounds g
      have happ : demoOM.call ctx (.methDescr "bytearray" "append") [.ref 3, .int (Int.fmod g 256)] [] rt2 = .ok .none rt3 := by
        change extCall (Proto.builtinOM demoProg) ctx (.methDescr "bytearray" "append") [.ref 3, .int (Int.fmod g 256)] [] rt2 = _
        unfold extCall
        have hget3 : getObj 3 rt2 = .ok (.inst { cls := .cls "bytearray", slots := #[.bytes []] }) rt2 := by
          simp [getObj, hrt2_3]
        simp [RomiPy.Stdlib.bytearrayMethod, RomiPy.Stdlib.readBytearray, RomiPy.readTagged,
          RomiPy.readTagged?, RomiPy.getTaggedSlot, RomiPy.writeTaggedSlots, RomiPy.FromPyVal.fromPyVal,
          hget3, setObj, rt3, show ¬ (Int.fmod (g : Int) 256 < 0) by omega,
          show ¬ (Int.fmod (g : Int) 256 > 255) by omega, bByte,
          bind, EStateM.bind, pure, EStateM.pure]
      simp [mkDemoSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
        _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd,
        methodParts, isFunction, withSelf,
        beginInstr, happ, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.CALL = 4 from rfl]; rfl)]
    -- 56: POP_TOP -> 57
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 52 56 [.none]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 57 [] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .POP_TOP, arg := 0 } rfl rfl]
      simp [mkDemoSt, execOp, POP_TOP, beginInstr, PyLean.Bytecode.stk, popN, pushAll,
        BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.POP_TOP = 1 from rfl])]
    -- 57: LOAD_CONST 2 ("gcd=%d len=%d") -> 58
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 56 57 []
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 58 [.str "gcd=%d len=%d"] fun ctx => by
      have := RomiPy.load_const_step demoProg demoOM (mkDemoSt rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 56 57 [])
        { op := .LOAD_CONST, arg := 2 } UserBytecode.StdlibDemo.code_0 (.str "gcd=%d len=%d") rfl rfl rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_CONST = 1 from rfl] using this)]
    -- 58: LOAD_FAST_BORROW 3 (g) -> 59
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 57 58 [.str "gcd=%d len=%d"]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 59 [.int g, .str "gcd=%d len=%d"] fun ctx => by
      have := RomiPy.load_fast_step demoProg demoOM (mkDemoSt rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 57 58 [.str "gcd=%d len=%d"])
        { op := .LOAD_FAST_BORROW, arg := 3 } (.int g) rfl (Or.inr rfl) rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_FAST_BORROW = 1 from rfl] using this)]
    -- 59: LOAD_GLOBAL 9 (len, push null) -> 64
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 58 59 [.int g, .str "gcd=%d len=%d"]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 64 [.null, .builtin "len", .int g, .str "gcd=%d len=%d"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .LOAD_GLOBAL, arg := 9 } rfl rfl]
      have hbi_dict3 : isExactDict (.ref 0) rt3 = .ok true rt3 := by
        simp [isExactDict, getObj, rt3, rt2, rt1, mathImportRt, rt0, demoBuiltinsRt,
          bind, EStateM.bind, pure, EStateM.pure]
      have hlen3 : dictGetStr (.ref 0) "len" rt3 = .ok (some (.builtin "len")) rt3 :=
        dictGetStr_at 0 _ "len" (.builtin "len") rt3 1 rfl rfl
          (by intro j hj; match j, hj with | 0, _ => simp)
      simp [mkDemoSt, execOp, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL, _PUSH_NULL_CONDITIONAL,
        loadGlobal, optItem, hbi_dict3, hlen3, getName, getCode, getFrame,
        hdemo_co, UserBytecode.StdlibDemo.code_0, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.LOAD_GLOBAL = 5 from rfl])]
    -- 64: LOAD_FAST_BORROW 4 (buf) -> 65
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 59 64 [.null, .builtin "len", .int g, .str "gcd=%d len=%d"]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 65 [.ref 3, .null, .builtin "len", .int g, .str "gcd=%d len=%d"] fun ctx => by
      have := RomiPy.load_fast_step demoProg demoOM (mkDemoSt rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 59 64 [.null, .builtin "len", .int g, .str "gcd=%d len=%d"])
        { op := .LOAD_FAST_BORROW, arg := 4 } (.ref 3) rfl (Or.inr rfl) rfl rfl ctx
      simpa [mkDemoSt, show instrSize Op.LOAD_FAST_BORROW = 1 from rfl] using this)]
    -- 65: CALL 1 (len(buf)) -> 69
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 64 65 [.ref 3, .null, .builtin "len", .int g, .str "gcd=%d len=%d"]
      rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 69 [.int 1, .int g, .str "gcd=%d len=%d"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .CALL, arg := 1 } rfl rfl]
      have hln : demoOM.call ctx (.builtin "len") [.ref 3] [] rt3 = .ok (.int 1) rt3 := by
        change extCall (Proto.builtinOM demoProg) ctx (.builtin "len") [.ref 3] [] rt3 = _
        unfold extCall
        have hget3 : getObj 3 rt3 = .ok (.inst { cls := .cls "bytearray", slots := #[.bytes [bByte]] }) rt3 := by
          simp [getObj, hrt3_3]
        simp [extLength, hget3, RomiPy.getTaggedSlot, bind, EStateM.bind, pure, EStateM.pure]
      simp [mkDemoSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
        _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd,
        methodParts, isFunction, withSelf,
        beginInstr, hln, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.CALL = 4 from rfl]; rfl)]
    -- 69: BUILD_TUPLE 2 -> 70
    rw [go1 (demo_step_f rt3 #[.int a, .int b, .ref 2, .int g, .ref 3] 65 69 [.int 1, .int g, .str "gcd=%d len=%d"]
      rt4 #[.int a, .int b, .ref 2, .int g, .ref 3] 70 [.ref 4, .str "gcd=%d len=%d"] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .BUILD_TUPLE, arg := 2 } rfl rfl]
      simp [mkDemoSt, execOp, BUILD_TUPLE, mkTuple, alloc, hrt3_sz, rt4, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.BUILD_TUPLE = 1 from rfl])]
  -- Branch on CPython 3.15.2's 4300-digit `int_max_str_digits` guard
  have h1_lim : (RomiPy.Gaps.natToBase 1 10).length ≤ RomiPy.Gaps.intMaxStrDigits := by decide
  have hcontains : ("gcd=%d len=%d").contains '%' = true := by simp [String.contains]
  by_cases hlim : (RomiPy.Gaps.natToBase g 10).length > RomiPy.Gaps.intMaxStrDigits
  · -- Case > 4300 digits: `demoTier1 a b = .error "ValueError"` and bytecode raises `ValueError`
    have hdt : demoTier1 a b = .error "ValueError" := by
      simp [demoTier1, g, hlim]
    rw [hdt]; dsimp only
    let rt5 : Rt := { rt4 with heap := rt4.heap.push (.tuple #[.str RomiPy.Gaps.intMaxStrDigitsMsg]) }
    let rt6 : Rt := { rt5 with heap := rt5.heap.push (.inst { cls := .cls "ValueError", exc := some { args := .ref 5, value := .none } }) }
    let st70 : St := mkDemoSt rt4 #[.int a, .int b, .ref 2, .int g, .ref 3] 69 70 [.ref 4, .str "gcd=%d len=%d"]
    let f70 : Frame := { st70.regs.frame with instrPtr := 70 }
    let rtTB : Rt := tracebackHere demoProg f70 (.ref 6) rt6
    let rtFinal : Rt := { rtTB with pyRecursionRemaining := rtTB.pyRecursionRemaining + 1 }
    refine ⟨.ref 6, rtFinal, ?_, ?_⟩
    · rw [hrun69]
      have hrt5_sz : rt5.heap.size = 6 := by simp [rt5, hrt4_sz]
      have hrt6_excInfo : rt6.excInfo = [.null] := rfl
      have hve : valueError (α := String) RomiPy.Gaps.intMaxStrDigitsMsg rt4 = .error (.exc (.ref 6)) rt6 := by
        simp [valueError, raiseS, raiseVal, newExc, mkTuple, alloc, setObject, topmostExc,
          topmostExc.go, hrt4_sz, hrt5_sz, hrt4_excInfo, hrt6_excInfo, rt5, rt6,
          bind, EStateM.bind, pure, EStateM.pure,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw]
      have hfmt : ∀ ctx, demoOM.binaryOp ctx 6 (.str "gcd=%d len=%d") (.ref 4) rt4 = .error (.exc (.ref 6)) rt6 := by
        intro ctx
        change extBinaryOp (Proto.builtinOM demoProg) ctx 6 (.str "gcd=%d len=%d") (.ref 4) rt4 = _
        unfold extBinaryOp
        have hf := RomiPy.Gaps.formatPercentStr_gcd_len_overflow (Proto.builtinOM demoProg) ctx 4 g 1 rt4 hrt4_tup hlim
        simp [hf, hcontains, hve, Functor.map, EStateM.map]
      have hstep : ∀ ctx, afterInstr demoProg (stepInstr demoProg demoOM ctx st70 6 0) = .raised (.ref 6) rtFinal := by
        intro ctx
        rw [RomiPy.stepInstr_fetch demoProg demoOM ctx st70 { op := .BINARY_OP, arg := 6 } rfl rfl]
        have hno_h : getExceptionHandler #[] 75 = none := rfl
        have hco_et : (demoProg[2]?.map (·.exceptiontable)).getD #[] = #[] := rfl
        simp [st70, f70, mkDemoSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hfmt ctx,
          PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift,
          MonadLift.monadLift, bind, EStateM.bind, pure, EStateM.pure,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw,
          show instrSize Op.BINARY_OP = 6 from rfl,
          afterInstr, unwind, hco_et, hno_h, entryFrame, leaveRecursivePy, frameClearAndPop, rtTB, rtFinal]
      rw [show (k + 2) + 1 = (k + 2) + 1 from rfl, runLoop, hstep]
    · have hrt6_6 : rt6.heap[6]? = some (.inst { cls := .cls "ValueError", exc := some { args := .ref 5, value := .none } }) := by
        change (rt5.heap.push _)[6]? = _
        have hrt5_sz : rt5.heap.size = 6 := by simp [rt5, hrt4_sz]
        rw [Array.getElem?_push, hrt5_sz]; simp
      have hrtFinal_6 : ∃ d, rtFinal.heap[6]? = some (.inst { cls := .cls "ValueError", exc := some d }) := by
        dsimp only [rtFinal, rtTB, tracebackHere]
        by_cases hinc : frameIncomplete demoProg f70 = true
        · simp [hinc, hrt6_6]
        · simp only [hinc, Bool.false_eq_true, ↓reduceIte, hrt6_6]
          have hsz6 : 6 < (rt6.heap.push (.traceback .none f70.code f70.instrPtr)).size := by
            simp [rt6, rt5, hrt4_sz]
          exact ⟨{ args := .ref 5, traceback := .ref rt6.heap.size }, by
            rw [Array.getElem?_setIfInBounds]
            simp only [↓reduceIte, Array.size_push]
            simp [rt6, rt5, hrt4_sz]⟩
      obtain ⟨d, hd⟩ := hrtFinal_6
      simp [typeOf, getObj, hd, bind, EStateM.bind, pure, EStateM.pure]
  · -- Case ≤ 4300 digits: `demoTier1 a b = .ok ...` and bytecode returns exact formatted string
    have hgx : (RomiPy.Gaps.natToBase g 10).length ≤ RomiPy.Gaps.intMaxStrDigits := by omega
    have hdt : demoTier1 a b = .ok ("gcd=" ++ RomiPy.Gaps.natToBase g 10 ++ " len=1") := by
      simp [demoTier1, g, hlim, show RomiPy.Gaps.natToBase 1 10 = "1" from rfl,
        show ¬(RomiPy.Gaps.intMaxStrDigits < "1".length) from by decide,
        show " len=" ++ "1" = " len=1" from rfl, String.append_assoc]
    rw [hdt]; dsimp only
    refine ⟨{ rt4 with pyRecursionRemaining := rt4.pyRecursionRemaining + 1 }, ?_⟩
    rw [hrun69]
    -- 70: BINARY_OP 6 ("gcd=%d len=%d" % (g, 1)) -> 76
    rw [go1 (demo_step_f rt4 #[.int a, .int b, .ref 2, .int g, .ref 3] 69 70 [.ref 4, .str "gcd=%d len=%d"]
      rt4 #[.int a, .int b, .ref 2, .int g, .ref 3] 76 [.str ("gcd=" ++ RomiPy.Gaps.natToBase g 10 ++ " len=1")] fun ctx => by
      rw [RomiPy.stepInstr_fetch demoProg demoOM ctx _ { op := .BINARY_OP, arg := 6 } rfl rfl]
      have hfmt : demoOM.binaryOp ctx 6 (.str "gcd=%d len=%d") (.ref 4) rt4 =
          .ok (.str ("gcd=" ++ RomiPy.Gaps.natToBase g 10 ++ " len=1")) rt4 := by
        change extBinaryOp (Proto.builtinOM demoProg) ctx 6 (.str "gcd=%d len=%d") (.ref 4) rt4 = _
        unfold extBinaryOp
        have hf := RomiPy.Gaps.formatPercentStr_gcd_len (Proto.builtinOM demoProg) ctx 4 g 1 rt4 hrt4_tup hgx h1_lim
        simp [hf, hcontains, show RomiPy.Gaps.natToBase 1 10 = "1" from rfl,
          Functor.map, EStateM.map, String.append_assoc]
      simp [mkDemoSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hfmt,
        PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, afterInstr, bind, EStateM.bind, pure, EStateM.pure,
        show instrSize Op.BINARY_OP = 6 from rfl])]
    -- 76: RETURN_VALUE + INTERPRETER_EXIT
    exact demo_ret rt4 #[.int a, .int b, .ref 2, .int g, .ref 3]
      (.str ("gcd=" ++ RomiPy.Gaps.natToBase g 10 ++ " len=1")) 70 76 [] k rfl

/-! ### High-level specification & proof -/

/-- Property (Proven): Complete specification of `demo_tier1` for all `a b : Int`:
1. Within 4300 decimal digits: returns `.ok ("gcd=" ++ toString (Int.gcd a b) ++ " len=1")`.
2. Beyond 4300 decimal digits: raises `ValueError` (matching CPython 3.15.2 `int_max_str_digits`).
3. Symmetry / commutativity: `demoTier1 a b = demoTier1 b a`.
4. Zero identity (both within and beyond 4300 digits). -/
def Tier1StdlibDemoSpec : Prop :=
  (∀ a b : Int,
    (toString (Int.gcd a b)).length ≤ 4300 →
    demoTier1 a b = .ok ("gcd=" ++ toString (Int.gcd a b) ++ " len=1")) ∧
  (∀ a b : Int,
    (toString (Int.gcd a b)).length > 4300 →
    demoTier1 a b = .error "ValueError") ∧
  (∀ a b : Int, demoTier1 a b = demoTier1 b a) ∧
  (∀ a : Int,
    ((toString a.natAbs).length ≤ 4300 → demoTier1 a 0 = .ok ("gcd=" ++ toString a.natAbs ++ " len=1")) ∧
    ((toString a.natAbs).length > 4300 → demoTier1 a 0 = .error "ValueError"))

theorem tier1StdlibDemoSpec_proven : Tier1StdlibDemoSpec := by
  have h1n : ¬ (4300 < ("1" : String).length) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hlim
    change (Int.gcd a b).repr.length ≤ 4300 at hlim
    have hn : ¬ (4300 < (Int.gcd a b).repr.length) := by omega
    simp [demoTier1, natToBase_ten_eq_toString, RomiPy.Gaps.intMaxStrDigits,
      show RomiPy.Gaps.natToBase 1 10 = "1" from rfl,
      show toString (Int.gcd a b) = (Int.gcd a b).repr from rfl, hn, h1n,
      show " len=" ++ "1" = " len=1" from rfl, String.append_assoc]
  · intro a b hover
    change 4300 < (Int.gcd a b).repr.length at hover
    simp [demoTier1, natToBase_ten_eq_toString, RomiPy.Gaps.intMaxStrDigits,
      show toString (Int.gcd a b) = (Int.gcd a b).repr from rfl, hover]
  · intro a b
    simp [demoTier1, natToBase_ten_eq_toString, Int.gcd, Nat.gcd_comm]
  · intro a
    refine ⟨?_, ?_⟩
    · intro hlim
      change a.natAbs.repr.length ≤ 4300 at hlim
      have hn : ¬ (4300 < a.natAbs.repr.length) := by omega
      simp [demoTier1, natToBase_ten_eq_toString, RomiPy.Gaps.intMaxStrDigits, Int.gcd,
        show RomiPy.Gaps.natToBase 1 10 = "1" from rfl,
        show toString a.natAbs = a.natAbs.repr from rfl, hn, h1n,
        show " len=" ++ "1" = " len=1" from rfl, String.append_assoc]
    · intro hover
      change 4300 < a.natAbs.repr.length at hover
      simp [demoTier1, natToBase_ten_eq_toString, RomiPy.Gaps.intMaxStrDigits, Int.gcd,
        show toString a.natAbs = a.natAbs.repr from rfl, hover]

end UserModels.Tier1StdlibRefined
