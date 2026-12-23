import PyLean.Bytecode.Exec
import RomiPy
import UserBytecode.WerkzeugHttpBytecode
import UserBytecode.WerkzeugRangeBytecode

/-!
Tier 1 Zero-Test Bytecode Refinement Showcase #1:
- `werkzeug.http.is_byte_range_valid` (`werkzeug/http.py:1486-1501`)
- `werkzeug.datastructures.Range.range_for_length` (`werkzeug/datastructures/range.py:69-83`)

Proves directly against the mechanically emitted CPython 3.15.2 bytecode
(`UserBytecode.WerkzeugHttp.program`) executed by `RomiPy.evalFunc` /
`PyLean.Bytecode.evalFrame` under `RomiPy.extOM`, with **zero** per-function
difftests and **zero** hybrid mode.
-/

namespace UserModels.WerkzeugRefined

open PyLean.Bytecode PyLean.Bytecode.Uop RomiPy

/-- Encode `Option Int` as a Python runtime value (`None` or exact `int`). -/
def optIntToVal : Option Int → Val
  | none => .none
  | some n => .int n

/-- Clean mirror of `werkzeug.http.is_byte_range_valid` (`werkzeug/http.py:1486-1501`). -/
def isByteRangeValid (start stop length : Option Int) : Bool :=
  if start.isNone != stop.isNone then
    false
  else
    match start, stop, length with
    | none, none, none => true
    | none, none, some l => decide (l ≥ 0)
    | some s, some e, none => decide (0 ≤ s ∧ s < e)
    | some s, some e, some l =>
      if s ≥ e then false else decide (0 ≤ s ∧ s < l)
    | _, _, _ => false

/-- Clean mirror of `werkzeug.datastructures.Range.range_for_length`
(`werkzeug/datastructures/range.py:69-83`). -/
def rangeForLength (units : String) (ranges : List (Int × Option Int))
    (length : Option Int) : Option (Int × Int) :=
  if units != "bytes" then
    none
  else
    match length, ranges with
    | some l, [(start0, end0)] =>
      let (s, e) := match end0 with
        | none =>
          let s' := if start0 < 0 then start0 + l else start0
          (s', l)
        | some e0 => (start0, e0)
      if isByteRangeValid (some s) (some e) (some l) then
        some (s, min e l)
      else
        none
    | _, _ => none

/-! ### Part 1: Parameterized bytecode execution of `is_byte_range_valid` -/

abbrev httpProg : Program := UserBytecode.WerkzeugHttp.program
abbrev httpOM : ObjModel := RomiPy.extOM httpProg

private theorem ext_law (P : Program) : Lawful (RomiPy.extOM P) :=
  RomiPy.extOM_lawful P RomiPy.defaultModules

/-- Build an `is_byte_range_valid` frame state at instruction pointer `ip` with stack `stack0`. -/
def mkHttpStGen (fo : Val) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (ip next : Nat) (stack0 : List Val) : St :=
  { regs := { rt := rt
              frame := { code := cidx, funcobj := fo, globals := globals, builtins := builtins,
                         locals := .null, instrPtr := ip, returnOffset := 0,
                         fast := #[s, v, l], stack := [], owner := .thread }
              prev := prev
              next := next }
    stack := stack0 }

section
variable {fo : Val}
local notation "mkHttpSt" => mkHttpStGen fo

private theorem http_cmp_bool_eq (P : Program) (ctx : Ctx) (a b : Bool) (rt : Rt) :
    (RomiPy.extOM P).richCompare ctx (.bool a) (.bool b) 3 rt = .ok (.bool (a != b)) rt := by
  show Proto.richCompareImpl (Proto.mkOM P 23) ctx (.bool a) (.bool b) 3 rt = _
  cases a <;> cases b <;>
  simp [Proto.richCompareImpl, typeOf, immType, Proto.userLookup, isSubtype,
    mroOf, Proto.payload, Proto.builtinCompare, Proto.intOf, Proto.ordResult,
    bind, EStateM.bind, pure, EStateM.pure] <;> rfl

private theorem http_step_cmp_bool (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (a b : Bool) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .COMPARE_OP, arg := 119 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.bool b :: .bool a :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 2) (.bool (a != b) :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .COMPARE_OP, arg := 119 } hfetch rfl]
  simp [mkHttpStGen, execOp, COMPARE_OP, _SPECIALIZE_COMPARE_OP, _COMPARE_OP, beginInstr,
    http_cmp_bool_eq P ctx a b rt, (ext_law P).true_bool,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_cmp_int (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (a b : Int) (arg ip next : Nat) (rest : List Val)
    (ins : Instr) (hins : ins = { op := .COMPARE_OP, arg := arg })
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some ins)
    (hlt : arg >>> 5 < 6) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.int b :: .int a :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 2)
        (.bool (match arg >>> 5 with
          | 0 => decide (a < b) | 1 => decide (a ≤ b) | 2 => decide (a = b)
          | 3 => !decide (a = b) | 4 => decide (b < a) | _ => decide (b ≤ a)) :: rest)) := by
  subst hins
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  exact RomiPy.compare_op_int_step P (RomiPy.extOM P) (ext_law P) _ { op := .COMPARE_OP, arg := arg }
    a b rest hfetch rfl rfl hlt ctx

private theorem http_step_load_none (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (ip next : Nat) (stack0 : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .LOAD_COMMON_CONSTANT, arg := 7 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next stack0)
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (.none :: stack0)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 7 } hfetch rfl]
  simp [mkHttpStGen, execOp, LOAD_COMMON_CONSTANT, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_load_false (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (ip next : Nat) (stack0 : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .LOAD_COMMON_CONSTANT, arg := 10 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next stack0)
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (.bool false :: stack0)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 10 } hfetch rfl]
  simp [mkHttpStGen, execOp, LOAD_COMMON_CONSTANT, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_is_none (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l x : Val) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .IS_OP, arg := 0 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.none :: x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (.bool (x == .none) :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .IS_OP, arg := 0 } hfetch rfl]
  cases x <;>
  simp [mkHttpStGen, execOp, IS_OP, pyIs, singletonVal, beginInstr, getRt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> rfl

private theorem http_step_copy1 (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l x : Val) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .COPY, arg := 1 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (x :: x :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .COPY, arg := 1 } hfetch rfl]
  simp [mkHttpStGen, execOp, COPY, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_copy2 (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l x y : Val) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .COPY, arg := 2 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (y :: x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (x :: y :: x :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .COPY, arg := 2 } hfetch rfl]
  simp [mkHttpStGen, execOp, COPY, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_swap2 (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l x y : Val) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .SWAP, arg := 2 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (y :: x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (x :: y :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .SWAP, arg := 2 } hfetch rfl]
  simp [mkHttpStGen, execOp, SWAP, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_pop_top (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l x : Val) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .POP_TOP, arg := 0 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) rest) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_TOP, arg := 0 } hfetch rfl]
  simp [mkHttpStGen, execOp, POP_TOP, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_to_bool (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (b : Bool) (ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .TO_BOOL, arg := 0 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.bool b :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 4) (.bool b :: rest)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .TO_BOOL, arg := 0 } hfetch rfl]
  simp [mkHttpStGen, execOp, TO_BOOL, _SPECIALIZE_TO_BOOL, _TO_BOOL, (ext_law P).true_bool, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem http_step_pjif (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (hco : P[cidx]? = some UserBytecode.WerkzeugHttp.code_0)
    (rt : Rt) (s v l : Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_FALSE, arg := arg })
    (hnt : UserBytecode.WerkzeugHttp.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.bool b :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (if !b then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_FALSE).deopt.caches = 1 := rfl
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_FALSE, arg := arg } hfetch rfl]
  cases b <;>
  simp [mkHttpStGen, execOp, POP_JUMP_IF_FALSE, _POP_JUMP_IF_FALSE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem http_step_pjit (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (hco : P[cidx]? = some UserBytecode.WerkzeugHttp.code_0)
    (rt : Rt) (s v l : Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_TRUE, arg := arg })
    (hnt : UserBytecode.WerkzeugHttp.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (.bool b :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (if b then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_TRUE).deopt.caches = 1 := rfl
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_TRUE, arg := arg } hfetch rfl]
  cases b <;>
  simp [mkHttpStGen, execOp, POP_JUMP_IF_TRUE, _POP_JUMP_IF_TRUE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem http_step_pjinn (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (hco : P[cidx]? = some UserBytecode.WerkzeugHttp.code_0)
    (rt : Rt) (s v l x : Val) (arg ip next : Nat) (rest : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_NOT_NONE, arg := arg })
    (hnt : UserBytecode.WerkzeugHttp.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next (x :: rest))
      (mkHttpSt cidx globals builtins prev rt s v l next (if x == .none then next + 3 else next + 2 + arg) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_NOT_NONE).deopt.caches = 1 := rfl
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_NOT_NONE, arg := arg } hfetch rfl]
  cases x <;>
  simp [mkHttpStGen, execOp, POP_JUMP_IF_NOT_NONE, _IS_NONE, _POP_JUMP_IF_FALSE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem http_step_load_small (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (arg ip next : Nat) (stack0 : List Val)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .LOAD_SMALL_INT, arg := arg }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next stack0)
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (.int arg :: stack0)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  exact RomiPy.load_small_int_step P (RomiPy.extOM P) _ { op := .LOAD_SMALL_INT, arg := arg } hfetch rfl ctx

private theorem http_step_lflf (P : Program) (cidx : Nat) (globals builtins : Val) (prev : List Frame)
    (rt : Rt) (s v l : Val) (ip next : Nat) (stack0 : List Val)
    (_hs : (s == .null) = false) (_hv : (v == .null) = false)
    (hfetch : (P[cidx]?).bind (·.instrs[next]?) = some { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 1 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt s v l ip next stack0)
      (mkHttpSt cidx globals builtins prev rt s v l next (next + 1) (v :: s :: stack0)) := by
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 1 } hfetch rfl]
  simp [mkHttpStGen, execOp, LOAD_FAST_BORROW_LOAD_FAST_BORROW, getLocal, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]; rfl

private theorem optIntToVal_ne_null (o : Option Int) : (optIntToVal o == .null) = false := by
  cases o <;> rfl

/-- Reusable execution of `werkzeug.http.is_byte_range_valid` in ANY program `P`
containing `UserBytecode.WerkzeugHttp.code_0` at index `cidx`, stepping from frame
entry `(ip = 0, next = 0, stack = [])` all the way to its `RETURN_VALUE` instruction
with `.bool (isByteRangeValid start stop length)` on top of the stack. -/
theorem isByteRangeValid_to_ret
    (P : Program) (cidx : Nat)
    (hco : P[cidx]? = some UserBytecode.WerkzeugHttp.code_0)
    (globals builtins : Val) (prev : List Frame)
    (start stop length : Option Int) (rt : Rt)
    (hpend : rt.pendingExc = .null) :
    ∃ (steps ip retIp : Nat),
      (P[cidx]?).bind (·.instrs[retIp]?) = some { op := .RETURN_VALUE, arg := 0 } ∧
      StepsTo P (RomiPy.extOM P) steps
        (mkHttpSt cidx globals builtins prev rt (optIntToVal start) (optIntToVal stop) (optIntToVal length) 0 0 [])
        (mkHttpSt cidx globals builtins prev rt (optIntToVal start) (optIntToVal stop) (optIntToVal length) ip retIp
          [.bool (isByteRangeValid start stop length)]) ∧
      steps ≤ 30 := by
  let sV := optIntToVal start
  let vV := optIntToVal stop
  let lV := optIntToVal length
  have hf : ∀ {idx : Nat} {ins : Instr},
      UserBytecode.WerkzeugHttp.code_0.instrs[idx]? = some ins →
      (P[cidx]?).bind (·.instrs[idx]?) = some ins := by
    intro idx ins hi; rw [hco]; exact hi
  have s0 : StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt sV vV lV 0 0 [])
      (mkHttpSt cidx globals builtins prev rt sV vV lV 0 2 []) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.resume_step P (RomiPy.extOM P) _ { op := .RESUME, arg := 0 } (hf rfl) rfl hpend ctx
  have s2 : StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt sV vV lV 0 2 [])
      (mkHttpSt cidx globals builtins prev rt sV vV lV 2 3 [sV]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } sV (hf rfl) (Or.inr rfl) rfl (optIntToVal_ne_null start) ctx
  have s3 := http_step_load_none (fo := fo) P cidx globals builtins prev rt sV vV lV 2 3 [sV] (hf rfl)
  have s4 := http_step_is_none (fo := fo) P cidx globals builtins prev rt sV vV lV sV 3 4 [] (hf rfl)
  have s5 : StepsTo P (RomiPy.extOM P) 1
      (mkHttpSt cidx globals builtins prev rt sV vV lV 4 5 [.bool (sV == .none)])
      (mkHttpSt cidx globals builtins prev rt sV vV lV 5 6 [vV, .bool (sV == .none)]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 1 } vV (hf rfl) (Or.inr rfl) rfl (optIntToVal_ne_null stop) ctx
  have s6 := http_step_load_none (fo := fo) P cidx globals builtins prev rt sV vV lV 5 6 [vV, .bool (sV == .none)] (hf rfl)
  have s7 := http_step_is_none (fo := fo) P cidx globals builtins prev rt sV vV lV vV 6 7 [.bool (sV == .none)] (hf rfl)
  have s8 := http_step_cmp_bool (fo := fo) P cidx globals builtins prev rt sV vV lV (sV == .none) (vV == .none) 7 8 [] (hf rfl)
  have pfx := s0.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
  cases start with
  | none =>
    cases stop with
    | some e =>
      dsimp only [sV, vV, optIntToVal] at pfx
      have j10 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt .none (.int e) lV true 3 8 10 [] (hf rfl) rfl
      have l13 := http_step_load_false (fo := fo) P cidx globals builtins prev rt .none (.int e) lV 10 13 [] (hf rfl)
      simp only [show (Val.none == Val.none) = true from rfl,
        show (Val.int e == Val.none) = false from rfl,
        show (true != false) = true from rfl] at pfx
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j10
      exact ⟨_, 13, 14, hf rfl, by simpa [isByteRangeValid, lV, optIntToVal] using pfx.trans (j10.trans l13), by decide⟩
    | none =>
      dsimp only [sV, vV, optIntToVal] at pfx
      have j10 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt .none .none lV false 3 8 10 [] (hf rfl) rfl
      have l15 : StepsTo P (RomiPy.extOM P) 1
          (mkHttpSt cidx globals builtins prev rt .none .none lV 10 15 [])
          (mkHttpSt cidx globals builtins prev rt .none .none lV 15 16 [.none]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } .none (hf rfl) (Or.inr rfl) rfl rfl ctx
      have j16 := http_step_pjinn (fo := fo) P cidx globals builtins prev hco rt .none .none lV .none 18 15 16 [] (hf rfl) rfl
      have l19 : StepsTo P (RomiPy.extOM P) 1
          (mkHttpSt cidx globals builtins prev rt .none .none lV 16 19 [])
          (mkHttpSt cidx globals builtins prev rt .none .none lV 19 20 [lV]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } lV (hf rfl) (Or.inr rfl) rfl (optIntToVal_ne_null length) ctx
      have l20 := http_step_load_none (fo := fo) P cidx globals builtins prev rt .none .none lV 19 20 [lV] (hf rfl)
      have i21 := http_step_is_none (fo := fo) P cidx globals builtins prev rt .none .none lV lV 20 21 [] (hf rfl)
      have c22 := http_step_copy1 (fo := fo) P cidx globals builtins prev rt .none .none lV (.bool (lV == .none)) 21 22 [] (hf rfl)
      have t23 := http_step_to_bool (fo := fo) P cidx globals builtins prev rt .none .none lV (lV == .none) 22 23 [.bool (lV == .none)] (hf rfl)
      simp only [show (Val.none == Val.none) = true from rfl, show (true != true) = false from rfl] at pfx
      simp only [Bool.not_false, ↓reduceIte, Nat.reduceAdd] at j10
      simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceAdd] at j16
      have pfx2 := pfx.trans (j10.trans (l15.trans (j16.trans (l19.trans (l20.trans (i21.trans (c22.trans t23)))))))
      cases length with
      | none =>
        dsimp only [lV, optIntToVal] at pfx2
        have j27 := http_step_pjit (fo := fo) P cidx globals builtins prev hco rt .none .none .none true 6 23 27 [.bool true] (hf rfl) rfl
        simp only [show (Val.none == Val.none) = true from rfl] at pfx2
        simp only [↓reduceIte, Nat.reduceAdd] at j27
        exact ⟨_, 27, 35, hf rfl, by simpa [isByteRangeValid, optIntToVal] using pfx2.trans j27, by decide⟩
      | some l =>
        dsimp only [lV, optIntToVal] at pfx2
        have j27 := http_step_pjit (fo := fo) P cidx globals builtins prev hco rt .none .none (.int l) false 6 23 27 [.bool false] (hf rfl) rfl
        have p30 := http_step_pop_top (fo := fo) P cidx globals builtins prev rt .none .none (.int l) (.bool false) 27 30 [] (hf rfl)
        have l31 : StepsTo P (RomiPy.extOM P) 1
            (mkHttpSt cidx globals builtins prev rt .none .none (.int l) 30 31 [])
            (mkHttpSt cidx globals builtins prev rt .none .none (.int l) 31 32 [.int l]) :=
          StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.int l) (hf rfl) (Or.inr rfl) rfl rfl ctx
        have l32 := http_step_load_small (fo := fo) P cidx globals builtins prev rt .none .none (.int l) 0 31 32 [.int l] (hf rfl)
        have c33 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt .none .none (.int l) l 0 172 32 33 [] _ rfl (hf rfl) (by omega)
        simp only [show (Val.int l == Val.none) = false from rfl] at pfx2
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j27
        simp only [Int.ofNat_zero] at l32
        simp only [show 172 >>> 5 = 5 from rfl] at c33
        exact ⟨_, 33, 35, hf rfl, by simpa [isByteRangeValid, optIntToVal] using pfx2.trans (j27.trans (p30.trans (l31.trans (l32.trans c33)))), by decide⟩
  | some s =>
    cases stop with
    | none =>
      dsimp only [sV, vV, optIntToVal] at pfx
      have j10 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) .none lV true 3 8 10 [] (hf rfl) rfl
      have l13 := http_step_load_false (fo := fo) P cidx globals builtins prev rt (.int s) .none lV 10 13 [] (hf rfl)
      simp only [show (Val.int s == Val.none) = false from rfl,
        show (Val.none == Val.none) = true from rfl,
        show (false != true) = true from rfl] at pfx
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j10
      exact ⟨_, 13, 14, hf rfl, by simpa [isByteRangeValid, lV, optIntToVal] using pfx.trans (j10.trans l13), by decide⟩
    | some e =>
      dsimp only [sV, vV, optIntToVal] at pfx
      have j10 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) lV false 3 8 10 [] (hf rfl) rfl
      have l15 : StepsTo P (RomiPy.extOM P) 1
          (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) lV 10 15 [])
          (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) lV 15 16 [.int s]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } (.int s) (hf rfl) (Or.inr rfl) rfl rfl ctx
      have j16 := http_step_pjinn (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) lV (.int s) 18 15 16 [] (hf rfl) rfl
      have l36 : StepsTo P (RomiPy.extOM P) 1
          (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) lV 16 36 [])
          (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) lV 36 37 [lV]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } lV (hf rfl) (Or.inr rfl) rfl (optIntToVal_ne_null length) ctx
      have j37 := http_step_pjinn (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) lV lV 23 36 37 [] (hf rfl) rfl
      simp only [show (Val.int s == Val.none) = false from rfl,
        show (Val.int e == Val.none) = false from rfl,
        show (false != false) = false from rfl] at pfx
      simp only [Bool.not_false, ↓reduceIte, Nat.reduceAdd] at j10
      simp only [show (Val.int s == Val.none) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j16
      have pfx2 := pfx.trans (j10.trans (l15.trans (j16.trans (l36.trans j37))))
      cases length with
      | none =>
        dsimp only [lV, optIntToVal] at pfx2
        simp only [show (Val.none == Val.none) = true from rfl, ↓reduceIte, Nat.reduceAdd] at pfx2
        have l40 := http_step_load_small (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none 0 37 40 [] (hf rfl)
        have l41 : StepsTo P (RomiPy.extOM P) 1
            (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) .none 40 41 [.int 0])
            (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) .none 41 42 [.int s, .int 0]) :=
          StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST, arg := 0 } (.int s) (hf rfl) (Or.inl rfl) rfl rfl ctx
        have sw42 := http_step_swap2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.int 0) (.int s) 41 42 [] (hf rfl)
        have c43 := http_step_copy2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.int s) (.int 0) 42 43 [] (hf rfl)
        have cmp44 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none 0 s 42 43 44 [.int s] _ rfl (hf rfl) (by omega)
        have c46 := http_step_copy1 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.bool (decide (0 ≤ s))) 44 46 [.int s] (hf rfl)
        have t47 := http_step_to_bool (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (decide (0 ≤ s)) 46 47 [.bool (decide (0 ≤ s)), .int s] (hf rfl)
        simp only [Int.ofNat_zero] at l40
        simp only [show 42 >>> 5 = 1 from rfl] at cmp44
        have pfx3 := pfx2.trans (l40.trans (l41.trans (sw42.trans (c43.trans (cmp44.trans (c46.trans t47))))))
        by_cases h0 : 0 ≤ s
        · have hd : decide (0 ≤ s) = true := decide_eq_true h0
          simp only [hd] at pfx3
          have j51 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) .none true 6 47 51 [.bool true, .int s] (hf rfl) rfl
          have p54 := http_step_pop_top (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.bool true) 51 54 [.int s] (hf rfl)
          have l55 : StepsTo P (RomiPy.extOM P) 1
              (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) .none 54 55 [.int s])
              (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) .none 55 56 [.int e, .int s]) :=
            StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 1 } (.int e) (hf rfl) (Or.inr rfl) rfl rfl ctx
          have cmp56 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none s e 2 55 56 [] _ rfl (hf rfl) (by omega)
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j51
          simp only [show 2 >>> 5 = 0 from rfl] at cmp56
          exact ⟨_, 56, 58, hf rfl, by simpa [isByteRangeValid, h0, optIntToVal] using pfx3.trans (j51.trans (p54.trans (l55.trans cmp56))), by decide⟩
        · have hd : decide (0 ≤ s) = false := decide_eq_false h0
          simp only [hd] at pfx3
          have j51 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) .none false 6 47 51 [.bool false, .int s] (hf rfl) rfl
          have sw59 := http_step_swap2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.int s) (.bool false) 51 59 [] (hf rfl)
          have p60 := http_step_pop_top (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) .none (.int s) 59 60 [.bool false] (hf rfl)
          simp only [Bool.not_false, ↓reduceIte, Nat.reduceAdd] at j51
          exact ⟨_, 60, 61, hf rfl, by simpa [isByteRangeValid, h0, optIntToVal] using pfx3.trans (j51.trans (sw59.trans p60)), by decide⟩
      | some l =>
        dsimp only [lV, optIntToVal] at pfx2
        simp only [show (Val.int l == Val.none) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at pfx2
        have l62 := http_step_lflf (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) 37 62 [] rfl rfl (hf rfl)
        have cmp63 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) s e 188 62 63 [] _ rfl (hf rfl) (by omega)
        simp only [show 188 >>> 5 = 5 from rfl] at cmp63
        have pfx3 := pfx2.trans (l62.trans cmp63)
        by_cases hge : s ≥ e
        · have hd : decide (e ≤ s) = true := decide_eq_true (by omega)
          simp only [hd] at pfx3
          have j65 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) (.int l) true 3 63 65 [] (hf rfl) rfl
          have l68 := http_step_load_false (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) 65 68 [] (hf rfl)
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j65
          exact ⟨_, 68, 69, hf rfl, by simpa [isByteRangeValid, hge, optIntToVal] using pfx3.trans (j65.trans l68), by decide⟩
        · have hd : decide (e ≤ s) = false := decide_eq_false (by omega)
          simp only [hd] at pfx3
          have j65 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) (.int l) false 3 63 65 [] (hf rfl) rfl
          have l70 := http_step_load_small (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) 0 65 70 [] (hf rfl)
          have l71 : StepsTo P (RomiPy.extOM P) 1
              (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) (.int l) 70 71 [.int 0])
              (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) (.int l) 71 72 [.int s, .int 0]) :=
            StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST, arg := 0 } (.int s) (hf rfl) (Or.inl rfl) rfl rfl ctx
          have sw72 := http_step_swap2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.int 0) (.int s) 71 72 [] (hf rfl)
          have c73 := http_step_copy2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.int s) (.int 0) 72 73 [] (hf rfl)
          have cmp74 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) 0 s 42 73 74 [.int s] _ rfl (hf rfl) (by omega)
          have c76 := http_step_copy1 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.bool (decide (0 ≤ s))) 74 76 [.int s] (hf rfl)
          have t77 := http_step_to_bool (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (decide (0 ≤ s)) 76 77 [.bool (decide (0 ≤ s)), .int s] (hf rfl)
          simp only [Bool.not_false, ↓reduceIte, Nat.reduceAdd] at j65
          simp only [Int.ofNat_zero] at l70
          simp only [show 42 >>> 5 = 1 from rfl] at cmp74
          have pfx4 := pfx3.trans (j65.trans (l70.trans (l71.trans (sw72.trans (c73.trans (cmp74.trans (c76.trans t77)))))))
          by_cases h0 : 0 ≤ s
          · have hd0 : decide (0 ≤ s) = true := decide_eq_true h0
            simp only [hd0] at pfx4
            have j81 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) (.int l) true 6 77 81 [.bool true, .int s] (hf rfl) rfl
            have p84 := http_step_pop_top (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.bool true) 81 84 [.int s] (hf rfl)
            have l85 : StepsTo P (RomiPy.extOM P) 1
                (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) (.int l) 84 85 [.int s])
                (mkHttpSt cidx globals builtins prev rt (.int s) (.int e) (.int l) 85 86 [.int l, .int s]) :=
              StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.int l) (hf rfl) (Or.inr rfl) rfl rfl ctx
            have cmp86 := http_step_cmp_int (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) s l 2 85 86 [] _ rfl (hf rfl) (by omega)
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at j81
            simp only [show 2 >>> 5 = 0 from rfl] at cmp86
            exact ⟨_, 86, 88, hf rfl, by simpa [isByteRangeValid, hge, h0, optIntToVal] using pfx4.trans (j81.trans (p84.trans (l85.trans cmp86))), by decide⟩
          · have hd0 : decide (0 ≤ s) = false := decide_eq_false h0
            simp only [hd0] at pfx4
            have j81 := http_step_pjif (fo := fo) P cidx globals builtins prev hco rt (.int s) (.int e) (.int l) false 6 77 81 [.bool false, .int s] (hf rfl) rfl
            have sw89 := http_step_swap2 (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.int s) (.bool false) 81 89 [] (hf rfl)
            have p90 := http_step_pop_top (fo := fo) P cidx globals builtins prev rt (.int s) (.int e) (.int l) (.int s) 89 90 [.bool false] (hf rfl)
            simp only [Bool.not_false, ↓reduceIte, Nat.reduceAdd] at j81
            exact ⟨_, 90, 91, hf rfl, by simpa [isByteRangeValid, hge, h0, optIntToVal] using pfx4.trans (j81.trans (sw89.trans p90)), by decide⟩

end

/-- Exact bytecode refinement for `werkzeug.http.is_byte_range_valid`:
for **all** `start stop length : Option Int`, any runtime `rt` with recursion headroom
and no pending exception, and any fuel `40 ≤ fuel`, executing the mechanically extracted
CPython 3.15.2 bytecode (`UserBytecode.WerkzeugHttp.program`) via `RomiPy.evalFunc`
under `RomiPy.extOM` returns `.ok (.bool (isByteRangeValid start stop length)) rt`. -/
theorem isByteRangeValid_refines_bytecode
    (start stop length : Option Int) (rt : Rt) (fuel : Nat)
    (hrec : 0 < rt.pyRecursionRemaining)
    (hpend : rt.pendingExc = .null)
    (hfuel : 40 ≤ fuel) :
    RomiPy.evalFunc UserBytecode.WerkzeugHttp.program
      (RomiPy.extOM UserBytecode.WerkzeugHttp.program)
      fuel UserBytecode.WerkzeugHttp.codeIdx_is_byte_range_valid
      [optIntToVal start, optIntToVal stop, optIntToVal length]
      .null .null rt =
    .ok (.bool (isByteRangeValid start stop length)) rt := by
  let rt' : Rt := { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 }
  have hrt_round : { rt' with pyRecursionRemaining := rt'.pyRecursionRemaining + 1 } = rt := by
    cases rt; simp [rt'] at hrec ⊢
  unfold RomiPy.evalFunc UserBytecode.WerkzeugHttp.codeIdx_is_byte_range_valid
  rw [RomiPy.evalFrame_entry httpProg httpOM fuel _ rt hrec]
  have hst_eq :
      ({ regs := { rt := rt'
                   frame := RomiPy.mkCallFrame httpProg 2 [optIntToVal start, optIntToVal stop, optIntToVal length] .null .null
                   prev := [entryFrame]
                   next := (RomiPy.mkCallFrame httpProg 2 [optIntToVal start, optIntToVal stop, optIntToVal length] .null .null).instrPtr }
         stack := (RomiPy.mkCallFrame httpProg 2 [optIntToVal start, optIntToVal stop, optIntToVal length] .null .null).stack } : St) =
      mkHttpStGen .none 2 .null .null [entryFrame] rt' (optIntToVal start) (optIntToVal stop) (optIntToVal length) 0 0 [] := by
    simp [RomiPy.mkCallFrame, mkHttpStGen, httpProg, UserBytecode.WerkzeugHttp.program,
      UserBytecode.WerkzeugHttp.code_0, List.range_succ]
  rw [hst_eq]
  obtain ⟨steps, ip, retIp, hret, hsteps, hle⟩ :=
    isByteRangeValid_to_ret (fo := .none) httpProg 2 rfl .null .null [entryFrame] start stop length rt' hpend
  obtain ⟨k, rfl⟩ : ∃ k, fuel = steps + (k + 2) := ⟨fuel - steps - 2, by omega⟩
  rw [hsteps (k + 2)]
  have := RomiPy.return_value_top httpProg httpOM k
    (mkHttpStGen .none 2 .null .null [entryFrame] rt' (optIntToVal start) (optIntToVal stop) (optIntToVal length) ip retIp
      [.bool (isByteRangeValid start stop length)])
    (.bool (isByteRangeValid start stop length)) [] _
    { op := .RETURN_VALUE, arg := 0 } rfl hret rfl rfl rfl rfl rfl
  simpa [mkHttpStGen, hrt_round] using this

/-! ### Part 2: High-level specifications & proofs -/

/-- Property 1 (Proven): Complete specification of `range_for_length` (bounds soundness +
exact explicit-range completeness) and `is_byte_range_valid` (including `None` branches). -/
def WerkzeugRangeExactSpec : Prop :=
  (∀ (units : String) (ranges : List (Int × Option Int)) (l s e : Int),
    rangeForLength units ranges (some l) = some (s, e) →
    0 ≤ s ∧ s < e ∧ e ≤ l) ∧
  (∀ (s0 e0 l : Int),
    0 ≤ s0 → s0 < e0 → s0 < l →
    rangeForLength "bytes" [(s0, some e0)] (some l) = some (s0, min e0 l)) ∧
  (∀ (l : Int),
    isByteRangeValid none none none = true ∧
    isByteRangeValid none none (some l) = decide (l ≥ 0) ∧
    isByteRangeValid (some l) none (some l) = false)

theorem werkzeugRangeExactSpec_proven : WerkzeugRangeExactSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro units ranges l s e h
    unfold rangeForLength at h
    by_cases hu : units != "bytes"
    · simp [hu] at h
    · simp [hu] at h
      cases ranges with
      | nil => simp at h
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at h
        | nil =>
          rcases p with ⟨start0, end0⟩
          cases end0 with
          | none =>
            dsimp only at h
            generalize hs' : (if start0 < 0 then start0 + l else start0) = s' at h
            by_cases hv : isByteRangeValid (some s') (some l) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : s' ≥ l
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h
          | some e0 =>
            dsimp only at h
            by_cases hv : isByteRangeValid (some start0) (some e0) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : start0 ≥ e0
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h
  · intro s0 e0 l hs hse hsl
    unfold rangeForLength isByteRangeValid
    have hge : ¬ (s0 ≥ e0) := by omega
    have hdec : decide (0 ≤ s0 ∧ s0 < l) = true := decide_eq_true ⟨hs, hsl⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.isNone_some, hge, hdec]
  · intro l
    simp [isByteRangeValid]

/-- Property 2 (Refuted on real werkzeug): RFC 9110 §14.1.2 requires that any
positive suffix-length `-suffixLen` against a positive `length` is satisfiable
and yields `(max 0 (length - suffixLen), length)`. -/
def WerkzeugSuffixRangeSatisfiable : Prop :=
  ∀ (suffixLen length : Int), suffixLen > 0 → length > 0 →
    rangeForLength "bytes" [(-suffixLen, none)] (some length) =
      some (max 0 (length - suffixLen), length)

theorem werkzeugSuffixRangeSatisfiable_refuted : ¬ WerkzeugSuffixRangeSatisfiable := by
  intro h
  have h1 := h 500 100 (by omega) (by omega)
  simp [rangeForLength, isByteRangeValid] at h1

/-! ### Part 3: Cross-function bytecode refinement of `Range.range_for_length` -/

/-- Combined CPython 3.15.2 program containing both `Range.range_for_length` (index `2`)
and `werkzeug.http.is_byte_range_valid` (index `3`). -/
def werkzeugCombinedProgram : Program :=
  #[RomiPy.trampolineCode, RomiPy.initCleanupCode,
    UserBytecode.WerkzeugRange.code_0, UserBytecode.WerkzeugHttp.code_0]

abbrev wProg : Program := werkzeugCombinedProgram
abbrev wOM : ObjModel := RomiPy.extOM wProg

private theorem w_law : Lawful wOM := RomiPy.extOM_lawful wProg RomiPy.defaultModules

/-- Pure heap layout builder for `Range(units, ranges)` + `http.is_byte_range_valid` + `builtins`. -/
def mkWerkzeugRt (units : String) (ranges : List (Int × Option Int)) : Rt :=
  let builtinsObj : Obj := .dict {
    entries := #[
      { hash := hashStr "len", key := .str "len", value := .builtin "len" },
      { hash := hashStr "min", key := .str "min", value := .builtin "min" }
    ], version := 1 }
  let globalsObj : Obj := .dict {
    entries := #[{ hash := hashStr "http", key := .str "http", value := .ref 4 }],
    version := 2 }
  let httpFuncObj : Obj := .func {
    code := 3, globals := .ref 1, builtins := .ref 0,
    name := "is_byte_range_valid", qualname := "is_byte_range_valid" }
  let httpDictObj : Obj := .dict {
    entries := #[{ hash := hashStr "is_byte_range_valid", key := .str "is_byte_range_valid", value := .ref 2 }],
    version := 3 }
  let httpModObj : Obj := .module "http" 3
  let selfDictObj : Obj := .dict {
    entries := #[
      { hash := hashStr "units", key := .str "units", value := .str units },
      { hash := hashStr "ranges", key := .str "ranges", value := .ref 6 }
    ], version := 4 }
  let rangesListObj : Obj := .list ((List.range ranges.length).map fun i => .ref (7 + i)).toArray
  let tupleObjs : Array Obj := (ranges.map fun (s, e) => .tuple #[.int s, optIntToVal e]).toArray
  let selfObj : Obj := .inst { cls := .cls "Range", dict := .ref 5 }
  { heap := (#[builtinsObj, globalsObj, httpFuncObj, httpDictObj, httpModObj, selfDictObj, rangesListObj] ++ tupleObjs).push selfObj
    nextVersion := 5 }

/-- `initWerkzeugEnv units ranges` returns `(self, globals, builtins)` and `mkWerkzeugRt units ranges`. -/
def initWerkzeugEnv (units : String) (ranges : List (Int × Option Int)) :
    Val × Val × Val × Rt :=
  (.ref (7 + ranges.length), .ref 1, .ref 0, mkWerkzeugRt units ranges)

/-- Build a `Range.range_for_length` frame state at `(ip, next)` with locals `fast` and stack `stack0`. -/
def mkRangeSt (rt : Rt) (fast : Array Val) (ip next : Nat) (stack0 : List Val) (retOff : Nat := 0) : St :=
  { regs := { rt := rt
              frame := { code := 2, funcobj := .none, globals := .ref 1, builtins := .ref 0,
                         locals := .null, instrPtr := ip, returnOffset := retOff,
                         fast := fast, stack := [], owner := .thread }
              prev := [entryFrame]
              next := next }
    stack := stack0 }

private theorem w_dictFind_go_hit (d : DictObj) (k : String) (rt : Rt) (idx : Nat) (e : DictEntry)
    (he : d.entries[idx]? = some e) (hk : e.key = .str k) (hh : e.hash = hashStr k) :
    ∀ (n i : Nat), i ≤ idx → idx < i + n →
      (∀ j, i ≤ j → j < idx → d.entries[j]?.map (·.key) ≠ some (.str k)) →
      dictFind.go (strKeyEq k) d (hashStr k) n i rt = .ok (some idx) rt
  | 0, _, h1, h2, _ => by omega
  | n + 1, i, h1, h2, hprev => by
    unfold dictFind.go
    by_cases heq : i = idx
    · subst heq
      have hkeq : strKeyEq k e.key rt = .ok true rt := by simp [strKeyEq, hk, pure, EStateM.pure]
      simp [he, hh, hkeq, bind, EStateM.bind, pure, EStateM.pure]
    · cases hget : d.entries[i]? with
      | none =>
        have : idx < d.entries.size := (Array.getElem?_eq_some_iff.mp he).1
        exact absurd (Array.getElem?_eq_none_iff.mp hget) (by omega)
      | some e' =>
        dsimp only
        by_cases hh' : e'.hash == hashStr k
        · rw [if_pos hh']
          have hne : e'.key ≠ .str k := fun hk' => hprev i (Nat.le_refl _) (by omega) (by simp [hget, hk'])
          have hkeq : strKeyEq k e'.key rt = .ok false rt := by
            cases hk' : e'.key <;> simp [strKeyEq, hk', pure, EStateM.pure] at hne ⊢
            exact hne
          simp only [hkeq, bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
          exact w_dictFind_go_hit d k rt idx e he hk hh n (i + 1) (by omega) (by omega) (fun j ha hb => hprev j (by omega) hb)
        · rw [if_neg hh']
          exact w_dictFind_go_hit d k rt idx e he hk hh n (i + 1) (by omega) (by omega) (fun j ha hb => hprev j (by omega) hb)

private theorem w_dictFind_go_none (d : DictObj) (k : String) (rt : Rt) :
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
        have hne : e.key ≠ .str k := fun hk => h i (Nat.le_refl _) (by omega) (by simp [hget, hk])
        have hkeq : strKeyEq k e.key rt = .ok false rt := by
          cases hk : e.key <;> simp [strKeyEq, hk, pure, EStateM.pure] at hne ⊢
          exact hne
        simp only [hkeq, bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
        exact w_dictFind_go_none d k rt n (i + 1) (fun j h1 h2 => h j (by omega) (by omega))
      · rw [if_neg hh]
        exact w_dictFind_go_none d k rt n (i + 1) (fun j h1 h2 => h j (by omega) (by omega))

private theorem w_dictGetStr_at (a : Nat) (d : DictObj) (k : String) (v : Val) (rt : Rt)
    (idx : Nat) (he : d.entries[idx]? = some { hash := hashStr k, key := .str k, value := v })
    (hget : rt.heap[a]? = some (.dict d))
    (hprev : ∀ j, j < idx → d.entries[j]?.map (·.key) ≠ some (.str k)) :
    dictGetStr (.ref a) k rt = .ok (some v) rt := by
  have hidx_lt : idx < d.entries.size := (Array.getElem?_eq_some_iff.mp he).1
  have hgo := w_dictFind_go_hit d k rt idx _ he rfl rfl d.entries.size 0 (Nat.zero_le _) (by omega) (fun j _ hb => hprev j hb)
  simp [dictGetStr, getDict, getObj, hget, dictFind, hgo, he, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_dictGetStr_none (a : Nat) (d : DictObj) (k : String) (rt : Rt)
    (hget : rt.heap[a]? = some (.dict d))
    (hmiss : ∀ j, j < d.entries.size → d.entries[j]?.map (·.key) ≠ some (.str k)) :
    dictGetStr (.ref a) k rt = .ok none rt := by
  have hgo := w_dictFind_go_none d k rt d.entries.size 0 (fun j _ h2 => hmiss j (by omega))
  simp [dictGetStr, getDict, getObj, hget, dictFind, hgo, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_inst_getAttr (P : Program) (ctx : Ctx) (rt : Rt) (a da : Nat)
    (clsName attrName : String) (v : Val)
    (hi : rt.heap[a]? = some (.inst { cls := .cls clsName, dict := .ref da }))
    (hd : dictGetStr (.ref da) attrName rt = .ok (some v) rt)
    (hu1 : Proto.userLookup (.cls clsName) "__getattribute__" rt = .ok none rt)
    (hu2 : Proto.userLookup (.cls clsName) "__getattr__" rt = .ok none rt)
    (htl : Proto.typeLookup (.cls clsName) attrName rt = .ok none rt)
    (hnot_cls : attrName ≠ "__class__") (hnot_dict : attrName ≠ "__dict__")
    (hnot_tag : clsName ≠ "complex" ∧ clsName ≠ "Fraction" ∧ clsName ≠ "Interpolation" ∧ clsName ≠ "Template") :
    (RomiPy.extOM P).getAttr ctx (.ref a) attrName rt = .ok v rt := by
  have hobj : getObj a rt = .ok (.inst { cls := .cls clsName, dict := .ref da }) rt := by simp [getObj, hi]
  have htp : typeOf (.ref a) rt = .ok (.cls clsName) rt := by
    simp [typeOf, hobj, bind, EStateM.bind, pure, EStateM.pure]
  have hga : ∀ k, (Proto.mkOM P (k + 1)).getAttr ctx (.ref a) attrName rt = .ok v rt := by
    intro k
    have hne_exc : isExcInstance (.ref a) rt = .ok false rt := by
      simp [isExcInstance, hobj, bind, EStateM.bind, pure, EStateM.pure]
    have hnot_tp : isType (.ref a) rt = .ok false rt := by
      simp [isType, hobj, bind, EStateM.bind, pure, EStateM.pure]
    show Proto.getAttrImpl (Proto.mkOM P k) ctx (.ref a) attrName rt = _
    unfold Proto.getAttrImpl
    have hgen : Proto.genericGetAttr (Proto.mkOM P k) ctx (.ref a) attrName rt = .ok v rt := by
      unfold Proto.genericGetAttr
      simp [htp, htl, hobj, hd, bind, EStateM.bind, pure, EStateM.pure]
    simp [hnot_cls, hnot_dict, hobj, Proto.excAttr, hne_exc, hnot_tp, htp, hu1, hu2, hgen,
      bind, EStateM.bind, pure, EStateM.pure]
  show extGetAttr (Proto.builtinOM P) ctx (.ref a) attrName rt = _
  unfold extGetAttr
  simp [hobj, hnot_tag.1, hnot_tag.2.1, hnot_tag.2.2.1, hnot_tag.2.2.2, bind, EStateM.bind]
  exact hga 23

private theorem w_mod_getAttr (P : Program) (ctx : Ctx) (rt : Rt) (a da : Nat)
    (m attrName : String) (v : Val)
    (hm : rt.heap[a]? = some (.module m da))
    (hd : dictGetStr (.ref da) attrName rt = .ok (some v) rt)
    (hnot_cls : attrName ≠ "__class__") :
    (RomiPy.extOM P).getAttr ctx (.ref a) attrName rt = .ok v rt := by
  have hobj : getObj a rt = .ok (.module m da) rt := by simp [getObj, hm]
  show extGetAttr (Proto.builtinOM P) ctx (.ref a) attrName rt = _
  unfold extGetAttr
  simp [hobj, bind, EStateM.bind]
  show Proto.getAttrImpl (Proto.mkOM P 23) ctx (.ref a) attrName rt = _
  unfold Proto.getAttrImpl
  simp [hnot_cls, hobj, hd, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_cmp_str_ne (P : Program) (ctx : Ctx) (rt : Rt) (a b : String) :
    (RomiPy.extOM P).richCompare ctx (.str a) (.str b) 3 rt = .ok (.bool (a != b)) rt := by
  have hu1 : Proto.userLookup (.cls "str") "__ne__" rt = .ok none rt := rfl
  have hc : (compare a b != .eq) = (a != b) := by
    by_cases hab : a = b
    · subst hab; simp [Std.LawfulEqOrd.compare_eq_iff_eq]
    · have hne : compare a b ≠ .eq := by
        intro h; exact hab ((Std.LawfulEqOrd.compare_eq_iff_eq (a := a) (b := b)).mp h)
      simp only [bne]
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hab]
  show Proto.richCompareImpl (Proto.mkOM P 23) ctx (.str a) (.str b) 3 rt = _
  unfold Proto.richCompareImpl
  simp [typeOf, immType, Proto.cmpDunder, Proto.opSwap, hu1, isSubtype, mroOf, Proto.payload,
    Proto.builtinCompare, Proto.ordResult, hc, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_len_list (P : Program) (ctx : Ctx) (rt : Rt) (a : Nat) (items : Array Val)
    (hl : rt.heap[a]? = some (.list items)) :
    (RomiPy.extOM P).call ctx (.builtin "len") [.ref a] [] rt = .ok (.int items.size) rt := by
  have hobj : getObj a rt = .ok (.list items) rt := by simp [getObj, hl]
  show extCall (Proto.builtinOM P) ctx (.builtin "len") [.ref a] [] rt = _
  unfold extCall
  have hlen : extLength (Proto.builtinOM P) ctx (.ref a) rt = .ok items.size rt := by
    unfold extLength
    have hbase : (Proto.builtinOM P).length ctx (.ref a) rt = .ok items.size rt := by
      show Proto.lengthImpl (Proto.mkOM P 23) ctx (.ref a) rt = _
      unfold Proto.lengthImpl
      simp [hobj, bind, EStateM.bind, pure, EStateM.pure]
    simp [hobj, hbase, bind, EStateM.bind]
  simp [hlen, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_min_int (P : Program) (ctx : Ctx) (rt : Rt) (a b : Int) :
    (RomiPy.extOM P).call ctx (.builtin "min") [.int a, .int b] [] rt = .ok (.int (min a b)) rt := by
  have hcmp : ∀ x y : Int, (Proto.mkOM P 23).richCompare ctx (.int x) (.int y) 0 rt = .ok (.bool (decide (x < y))) rt := by
    intro x y
    have hu1 : Proto.userLookup (.cls "int") "__lt__" rt = .ok none rt := rfl
    have hu2 : Proto.userLookup (.cls "int") "__gt__" rt = .ok none rt := rfl
    have hlt : (compare x y == .lt) = decide (x < y) := by
      simp only [compare, compareOfLessAndEq]
      split <;> simp_all
      split <;> simp_all <;> omega
    show Proto.richCompareImpl (Proto.mkOM P 22) ctx (.int x) (.int y) 0 rt = _
    unfold Proto.richCompareImpl
    simp [typeOf, immType, Proto.cmpDunder, Proto.opSwap, hu1, hu2, isSubtype, mroOf, Proto.payload,
      Proto.builtinCompare, Proto.intOf, Proto.ordResult, hlt, bind, EStateM.bind, pure, EStateM.pure]
  have htr : ∀ c : Bool, (Proto.mkOM P 23).isTrue ctx (.bool c) rt = .ok c rt := by
    intro c
    show Proto.isTrueImpl (Proto.mkOM P 22) ctx (.bool c) rt = _
    unfold Proto.isTrueImpl
    simp [pure, EStateM.pure]
  show extCall (Proto.builtinOM P) ctx (.builtin "min") [.int a, .int b] [] rt = _
  unfold extCall
  show Proto.callImpl P (Proto.mkOM P 23) ctx (.builtin "min") [.int a, .int b] [] rt = _
  unfold Proto.callImpl
  simp [Proto.callBuiltin, Proto.minMax, Proto.kwGet, Proto.cmpBool, hcmp, htr,
    bind, EStateM.bind, pure, EStateM.pure, List.forIn_cons, List.forIn_nil]
  by_cases h : b < a
  · simp [h, pure, EStateM.pure, show min a b = b by change (if a ≤ b then a else b) = b; rw [if_neg (by omega)]]
  · simp [h, pure, EStateM.pure, show min a b = a by change (if a ≤ b then a else b) = a; rw [if_pos (by omega)]]

private theorem w_list_get0 (P : Program) (ctx : Ctx) (rt : Rt) (a : Nat) (x : Val)
    (hl : rt.heap[a]? = some (.list #[x])) :
    (RomiPy.extOM P).binaryOp ctx 26 (.ref a) (.int 0) rt = .ok x rt := by
  have hobj : getObj a rt = .ok (.list #[x]) rt := by simp [getObj, hl]
  have hu1 : Proto.userLookup (.cls "list") "__getitem__" rt = .ok none rt := rfl
  have hs0 : ¬(PyLean.ssizeMax < 0 ∨ 0 < PyLean.ssizeMin) := by decide
  show Proto.binaryOpImpl (Proto.mkOM P 23) ctx 26 (.ref a) (.int 0) rt = _
  unfold Proto.binaryOpImpl
  simp only [show ((26 : Nat) == 26) = true from rfl, ↓reduceIte]
  unfold Proto.getItemImpl
  simp [typeOf, hobj, hu1, Proto.payload, Proto.asIndex, Proto.indexSsize, hs0,
    bind, EStateM.bind, pure, EStateM.pure]

private theorem w_int_add (P : Program) (ctx : Ctx) (rt : Rt) (a b : Int) :
    (RomiPy.extOM P).binaryOp ctx 13 (.int a) (.int b) rt = .ok (.int (a + b)) rt :=
  (ext_law P).add_int ctx 13 a b rt (Or.inr rfl)

private theorem w_unpack_tuple2 (P : Program) (ctx : Ctx) (rt : Rt) (a : Nat) (v0 v1 : Val)
    (ht : rt.heap[a]? = some (.tuple #[v0, v1])) :
    unpackIterable (RomiPy.extOM P) ctx (.ref a) 2 none rt =
      .ok [v0, v1] { rt with heap := rt.heap.push (.tupleIter none 2) } := by
  let itAddr := rt.heap.size
  let rt0 : Rt := { rt with heap := rt.heap.push (.tupleIter (some a) 0) }
  let rt1 : Rt := { rt with heap := rt.heap.push (.tupleIter (some a) 1) }
  let rt2 : Rt := { rt with heap := rt.heap.push (.tupleIter (some a) 2) }
  let rt3 : Rt := { rt with heap := rt.heap.push (.tupleIter none 2) }
  have hobj_a : getObj a rt = .ok (.tuple #[v0, v1]) rt := by simp [getObj, ht]
  have hlt_a : a < itAddr := (Array.getElem?_eq_some_iff.mp ht).1
  have hobj_a0 : getObj a rt0 = .ok (.tuple #[v0, v1]) rt0 := by
    simp [getObj, rt0, Array.getElem?_push, ht, show a ≠ rt.heap.size by omega]
  have hobj_a1 : getObj a rt1 = .ok (.tuple #[v0, v1]) rt1 := by
    simp [getObj, rt1, Array.getElem?_push, ht, show a ≠ rt.heap.size by omega]
  have hobj_a2 : getObj a rt2 = .ok (.tuple #[v0, v1]) rt2 := by
    simp [getObj, rt2, Array.getElem?_push, ht, show a ≠ rt.heap.size by omega]
  have hset_push : ∀ (o1 o2 : Obj),
      { rt with heap := (rt.heap.push o1).setIfInBounds itAddr o2 } = { rt with heap := rt.heap.push o2 } := by
    intro o1 o2
    congr 1
    apply Array.ext
    · simp [Array.size_setIfInBounds, Array.size_push]
    · intro i hi1 hi2
      apply Option.some.inj
      rw [← Array.getElem?_eq_getElem hi1, ← Array.getElem?_eq_getElem hi2, Array.getElem?_setIfInBounds]
      by_cases heq : i = itAddr
      · subst heq; simp [itAddr]
      · rw [if_neg (Ne.symm heq)]
        simp only [Array.getElem?_push, show i ≠ rt.heap.size from heq, ↓reduceIte]
  have hget_it0 : getObj itAddr rt0 = .ok (.tupleIter (some a) 0) rt0 := by
    simp [getObj, rt0, itAddr, Array.getElem?_push]
  have hget_it1 : getObj itAddr rt1 = .ok (.tupleIter (some a) 1) rt1 := by
    simp [getObj, rt1, itAddr, Array.getElem?_push]
  have hget_it2 : getObj itAddr rt2 = .ok (.tupleIter (some a) 2) rt2 := by
    simp [getObj, rt2, itAddr, Array.getElem?_push]
  have hgi : (RomiPy.extOM P).getIter ctx (.ref a) rt = .ok (.ref itAddr) rt0 := by
    show Proto.getIterImpl (Proto.mkOM P 23) ctx (.ref a) rt = _
    unfold Proto.getIterImpl
    simp [hobj_a, alloc, rt0, itAddr, bind, EStateM.bind, pure, EStateM.pure]
  have hn0 : iterNextOpt (RomiPy.extOM P) ctx (.ref itAddr) rt0 = .ok (some v0) rt1 := by
    unfold iterNextOpt tryExc
    have hi : (RomiPy.extOM P).iterNext ctx (.ref itAddr) rt0 = .ok (some v0) rt1 := by
      show extIterNext (Proto.builtinOM P) ctx (.ref itAddr) rt0 = _
      unfold extIterNext
      simp only [hget_it0, bind, EStateM.bind]
      show Proto.iterNextImpl (Proto.mkOM P 23) ctx (.ref itAddr) rt0 = _
      unfold Proto.iterNextImpl
      simp [hget_it0, hobj_a0, setObj, rt0, rt1, hset_push, bind, EStateM.bind, pure, EStateM.pure]
    simp [hi, bind, EStateM.bind, pure, EStateM.pure]
  have hn1 : iterNextOpt (RomiPy.extOM P) ctx (.ref itAddr) rt1 = .ok (some v1) rt2 := by
    unfold iterNextOpt tryExc
    have hi : (RomiPy.extOM P).iterNext ctx (.ref itAddr) rt1 = .ok (some v1) rt2 := by
      show extIterNext (Proto.builtinOM P) ctx (.ref itAddr) rt1 = _
      unfold extIterNext
      simp only [hget_it1, bind, EStateM.bind]
      show Proto.iterNextImpl (Proto.mkOM P 23) ctx (.ref itAddr) rt1 = _
      unfold Proto.iterNextImpl
      simp [hget_it1, hobj_a1, setObj, rt1, rt2, hset_push, bind, EStateM.bind, pure, EStateM.pure]
    simp [hi, bind, EStateM.bind, pure, EStateM.pure]
  have hn2 : iterNextOpt (RomiPy.extOM P) ctx (.ref itAddr) rt2 = .ok none rt3 := by
    unfold iterNextOpt tryExc
    have hi : (RomiPy.extOM P).iterNext ctx (.ref itAddr) rt2 = .ok none rt3 := by
      show extIterNext (Proto.builtinOM P) ctx (.ref itAddr) rt2 = _
      unfold extIterNext
      simp only [hget_it2, bind, EStateM.bind]
      show Proto.iterNextImpl (Proto.mkOM P 23) ctx (.ref itAddr) rt2 = _
      unfold Proto.iterNextImpl
      simp [hget_it2, hobj_a2, setObj, rt2, rt3, hset_push, bind, EStateM.bind, pure, EStateM.pure]
    simp [hi, bind, EStateM.bind, pure, EStateM.pure]
  unfold unpackIterable
  simp [tryExc, hgi, unpackIterable.first, hn0, hn1, hn2, rt3, bind, EStateM.bind, pure, EStateM.pure]

private theorem w_step_pjif_gen (P : Program) (hco : P[2]? = some UserBytecode.WerkzeugRange.code_0)
    (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val) (retOff : Nat := 0)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_FALSE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkRangeSt rt fast ip next (.bool b :: rest) retOff)
      (mkRangeSt rt fast next (if !b then next + 2 + arg else next + 3) rest retOff) := by
  have hc : (uninstr Op.POP_JUMP_IF_FALSE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_FALSE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_FALSE, arg := arg } hf rfl]
  cases b <;>
  simp [mkRangeSt, execOp, POP_JUMP_IF_FALSE, _POP_JUMP_IF_FALSE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem w_step_pjif (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_FALSE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN)
    (retOff : Nat := 0) :
    StepsTo wProg wOM 1
      (mkRangeSt rt fast ip next (.bool b :: rest) retOff)
      (mkRangeSt rt fast next (if !b then next + 2 + arg else next + 3) rest retOff) :=
  w_step_pjif_gen wProg rfl rt fast b arg ip next rest retOff hfetch hnt

private theorem w_step_pjit_gen (P : Program) (hco : P[2]? = some UserBytecode.WerkzeugRange.code_0)
    (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_TRUE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkRangeSt rt fast ip next (.bool b :: rest))
      (mkRangeSt rt fast next (if b then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_TRUE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_TRUE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_TRUE, arg := arg } hf rfl]
  cases b <;>
  simp [mkRangeSt, execOp, POP_JUMP_IF_TRUE, _POP_JUMP_IF_TRUE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem w_step_pjit (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_TRUE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo wProg wOM 1
      (mkRangeSt rt fast ip next (.bool b :: rest))
      (mkRangeSt rt fast next (if b then next + 2 + arg else next + 3) rest) :=
  w_step_pjit_gen wProg rfl rt fast b arg ip next rest hfetch hnt

private theorem w_step_pjin_gen (P : Program) (hco : P[2]? = some UserBytecode.WerkzeugRange.code_0)
    (rt : Rt) (fast : Array Val) (x : Val) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_NONE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkRangeSt rt fast ip next (x :: rest))
      (mkRangeSt rt fast next (if x == .none then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_NONE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_NONE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_NONE, arg := arg } hf rfl]
  cases x <;>
  simp [mkRangeSt, execOp, POP_JUMP_IF_NONE, _IS_NONE, _POP_JUMP_IF_TRUE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem w_step_pjin (rt : Rt) (fast : Array Val) (x : Val) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_NONE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo wProg wOM 1
      (mkRangeSt rt fast ip next (x :: rest))
      (mkRangeSt rt fast next (if x == .none then next + 2 + arg else next + 3) rest) :=
  w_step_pjin_gen wProg rfl rt fast x arg ip next rest hfetch hnt

private theorem w_step_pjinn_gen (P : Program) (hco : P[2]? = some UserBytecode.WerkzeugRange.code_0)
    (rt : Rt) (fast : Array Val) (x : Val) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_NOT_NONE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkRangeSt rt fast ip next (x :: rest))
      (mkRangeSt rt fast next (if x == .none then next + 3 else next + 2 + arg) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_NOT_NONE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_NOT_NONE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_JUMP_IF_NOT_NONE, arg := arg } hf rfl]
  cases x <;>
  simp [mkRangeSt, execOp, POP_JUMP_IF_NOT_NONE, _IS_NONE, _POP_JUMP_IF_FALSE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize] <;> omega

private theorem w_step_pjinn (rt : Rt) (fast : Array Val) (x : Val) (arg ip next : Nat) (rest : List Val)
    (hfetch : UserBytecode.WerkzeugRange.code_0.instrs[next]? = some { op := .POP_JUMP_IF_NOT_NONE, arg := arg })
    (hnt : UserBytecode.WerkzeugRange.code_0.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo wProg wOM 1
      (mkRangeSt rt fast ip next (x :: rest))
      (mkRangeSt rt fast next (if x == .none then next + 3 else next + 2 + arg) rest) :=
  w_step_pjinn_gen wProg rfl rt fast x arg ip next rest hfetch hnt

/-- Full cross-function bytecode refinement for `Range.range_for_length`:
for **all** `units : String`, `ranges : List (Int × Option Int)`, `length : Option Int`,
and `fuel ≥ 100`, executing `UserBytecode.WerkzeugRange.code_0` inside
`werkzeugCombinedProgram` (with real nested `CALL 3` dispatching into
`UserBytecode.WerkzeugHttp.code_0` via `isByteRangeValid_to_ret`) matches
`rangeForLength units ranges length` exactly! -/
def RangeForLengthRefines : Prop :=
  ∀ (units : String) (ranges : List (Int × Option Int)) (length : Option Int) (fuel : Nat),
    100 ≤ fuel →
    let (selfV, globalsV, builtinsV, rt0) := initWerkzeugEnv units ranges
    ∃ (res : Val) (rt' : Rt),
      RomiPy.evalFunc werkzeugCombinedProgram (RomiPy.extOM werkzeugCombinedProgram)
        fuel 2 [selfV, optIntToVal length] globalsV builtinsV rt0 = .ok res rt' ∧
      match rangeForLength units ranges length with
      | none => res = .none
      | some (s, e) => ∃ a, res = .ref a ∧ rt'.heap[a]? = some (.tuple #[.int s, .int e])

private theorem w_heap_lt7 (units : String) (ranges : List (Int × Option Int)) (i : Nat) (hi : i < 7) :
    (mkWerkzeugRt units ranges).heap[i]? =
      (#[.dict { entries := #[{ hash := hashStr "len", key := .str "len", value := .builtin "len" },
                              { hash := hashStr "min", key := .str "min", value := .builtin "min" }], version := 1 },
         .dict { entries := #[{ hash := hashStr "http", key := .str "http", value := .ref 4 }], version := 2 },
         .func { code := 3, globals := .ref 1, builtins := .ref 0, name := "is_byte_range_valid", qualname := "is_byte_range_valid" },
         .dict { entries := #[{ hash := hashStr "is_byte_range_valid", key := .str "is_byte_range_valid", value := .ref 2 }], version := 3 },
         .module "http" 3,
         .dict { entries := #[{ hash := hashStr "units", key := .str "units", value := .str units },
                              { hash := hashStr "ranges", key := .str "ranges", value := .ref 6 }], version := 4 },
         .list ((List.range ranges.length).map fun j => .ref (7 + j)).toArray] : Array Obj)[i]? := by
  dsimp only [mkWerkzeugRt]
  rw [Array.getElem?_push, if_neg (by simp; omega), Array.getElem?_append_left (by simp; omega)]

set_option maxRecDepth 2048 in
theorem rangeForLength_refines_bytecode : RangeForLengthRefines := by
  intro units ranges length fuel hfuel
  dsimp only [initWerkzeugEnv]
  let rt0 := mkWerkzeugRt units ranges
  let rt := { rt0 with pyRecursionRemaining := rt0.pyRecursionRemaining - 1 }
  let selfAddr := 7 + ranges.length
  have hrec0 : 0 < rt0.pyRecursionRemaining := by
    show 0 < (mkWerkzeugRt units ranges).pyRecursionRemaining
    dsimp only [mkWerkzeugRt]; decide
  have hpend : rt.pendingExc = .null := rfl
  have hco2 : wProg[2]? = some UserBytecode.WerkzeugRange.code_0 := rfl
  have hco3 : wProg[3]? = some UserBytecode.WerkzeugHttp.code_0 := rfl
  have hf2 : ∀ {idx : Nat} {ins : Instr},
      UserBytecode.WerkzeugRange.code_0.instrs[idx]? = some ins →
      (wProg[2]?).bind (·.instrs[idx]?) = some ins := by
    intro idx ins hi; rw [hco2]; exact hi
  -- Heap lookup facts on `rt`
  have hrt_0 : rt.heap[0]? = some (.dict { entries := #[{ hash := hashStr "len", key := .str "len", value := .builtin "len" }, { hash := hashStr "min", key := .str "min", value := .builtin "min" }], version := 1 }) := w_heap_lt7 units ranges 0 (by omega)
  have hrt_1 : rt.heap[1]? = some (.dict { entries := #[{ hash := hashStr "http", key := .str "http", value := .ref 4 }], version := 2 }) := w_heap_lt7 units ranges 1 (by omega)
  have hrt_2 : rt.heap[2]? = some (.func { code := 3, globals := .ref 1, builtins := .ref 0, name := "is_byte_range_valid", qualname := "is_byte_range_valid" }) := w_heap_lt7 units ranges 2 (by omega)
  have hrt_3 : rt.heap[3]? = some (.dict { entries := #[{ hash := hashStr "is_byte_range_valid", key := .str "is_byte_range_valid", value := .ref 2 }], version := 3 }) := w_heap_lt7 units ranges 3 (by omega)
  have hrt_4 : rt.heap[4]? = some (.module "http" 3) := w_heap_lt7 units ranges 4 (by omega)
  have hrt_5 : rt.heap[5]? = some (.dict { entries := #[{ hash := hashStr "units", key := .str "units", value := .str units }, { hash := hashStr "ranges", key := .str "ranges", value := .ref 6 }], version := 4 }) := w_heap_lt7 units ranges 5 (by omega)
  have hrt_6 : rt.heap[6]? = some (.list ((List.range ranges.length).map fun i => .ref (7 + i)).toArray) := w_heap_lt7 units ranges 6 (by omega)
  have hrt_self : rt.heap[selfAddr]? = some (.inst { cls := .cls "Range", dict := .ref 5 }) := by
    dsimp only [rt, rt0, mkWerkzeugRt]
    rw [Array.getElem?_push]
    simp [selfAddr, Array.size_append, Array.size_map, List.length_map]
    omega
  have hd_units : dictGetStr (.ref 5) "units" rt = .ok (some (.str units)) rt :=
    w_dictGetStr_at 5 _ "units" (.str units) rt 0 rfl hrt_5 (by intro j hj; omega)
  have hd_ranges : dictGetStr (.ref 5) "ranges" rt = .ok (some (.ref 6)) rt :=
    w_dictGetStr_at 5 _ "ranges" (.ref 6) rt 1 rfl hrt_5 (by intro j hj; match j, hj with | 0, _ => simp)
  have hd_len : dictGetStr (.ref 0) "len" rt = .ok (some (.builtin "len")) rt :=
    w_dictGetStr_at 0 _ "len" (.builtin "len") rt 0 rfl hrt_0 (by intro j hj; omega)
  have hd_min : dictGetStr (.ref 0) "min" rt = .ok (some (.builtin "min")) rt :=
    w_dictGetStr_at 0 _ "min" (.builtin "min") rt 1 rfl hrt_0 (by intro j hj; match j, hj with | 0, _ => simp)
  have hd_g_len : dictGetStr (.ref 1) "len" rt = .ok none rt :=
    w_dictGetStr_none 1 _ "len" rt hrt_1 (by intro j hj; match j, hj with | 0, _ => simp)
  have hd_g_min : dictGetStr (.ref 1) "min" rt = .ok none rt :=
    w_dictGetStr_none 1 _ "min" rt hrt_1 (by intro j hj; match j, hj with | 0, _ => simp)
  have hd_http : dictGetStr (.ref 1) "http" rt = .ok (some (.ref 4)) rt :=
    w_dictGetStr_at 1 _ "http" (.ref 4) rt 0 rfl hrt_1 (by intro j hj; omega)
  have hd_ibv : dictGetStr (.ref 3) "is_byte_range_valid" rt = .ok (some (.ref 2)) rt :=
    w_dictGetStr_at 3 _ "is_byte_range_valid" (.ref 2) rt 0 rfl hrt_3 (by intro j hj; omega)
  have hret_none : ∀ (fast : Array Val) (ip : Nat) (k : Nat), 4 ≤ k →
      runLoop wProg wOM k (mkRangeSt rt fast ip 49 []) = .ok .none { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 } := by
    intro fast ip k hk
    have l49 : StepsTo wProg wOM 1 (mkRangeSt rt fast ip 49 []) (mkRangeSt rt fast 49 50 [.none]) :=
      StepsTo.single _ _ _ _ fun ctx => by
        rw [RomiPy.stepInstr_fetch wProg wOM ctx (mkRangeSt rt fast ip 49 []) { op := .LOAD_COMMON_CONSTANT, arg := 7 } (hf2 rfl) rfl]
        simp [mkRangeSt, execOp, LOAD_COMMON_CONSTANT, beginInstr,
          PyLean.Bytecode.stk, popN, pushAll, BM.lift,
          afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
    obtain ⟨kr, rfl⟩ : ∃ kr, k = 1 + (kr + 2) := ⟨k - 3, by omega⟩
    rw [l49 (kr + 2)]
    exact RomiPy.return_value_top wProg wOM kr (mkRangeSt rt fast 49 50 [.none]) .none [] _ { op := .RETURN_VALUE, arg := 0 } rfl (hf2 rfl) rfl rfl rfl rfl rfl
  -- Start executing `evalFunc`
  have hentry :
      RomiPy.evalFunc wProg wOM fuel 2 [.ref selfAddr, optIntToVal length] (.ref 1) (.ref 0) rt0 =
        runLoop wProg wOM fuel (mkRangeSt rt #[.ref selfAddr, optIntToVal length, .null, .null] 0 0 []) := by
    unfold RomiPy.evalFunc
    rw [RomiPy.evalFrame_entry wProg wOM fuel _ rt0 hrec0]
    congr 1
    simp [RomiPy.mkCallFrame, mkRangeSt, hco2, UserBytecode.WerkzeugRange.code_0, List.range_succ, rt]
  -- Common prefix (0..16): check `self.units != "bytes"`
  let lV := optIntToVal length
  let f0 : Array Val := #[.ref selfAddr, lV, .null, .null]
  have s0 : StepsTo wProg wOM 1 (mkRangeSt rt f0 0 0 []) (mkRangeSt rt f0 0 2 []) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.resume_step wProg wOM (mkRangeSt rt f0 0 0 []) { op := .RESUME, arg := 0 } (hf2 rfl) rfl hpend ctx
  have s2 : StepsTo wProg wOM 1 (mkRangeSt rt f0 0 2 []) (mkRangeSt rt f0 2 3 [.ref selfAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 0 } (.ref selfAddr) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
  have s3 : StepsTo wProg wOM 1 (mkRangeSt rt f0 2 3 [.ref selfAddr]) (mkRangeSt rt f0 3 13 [.str units]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_ATTR, arg := 0 } (hf2 rfl) rfl]
      have hga := w_inst_getAttr wProg ctx rt selfAddr 5 "Range" "units" (.str units) hrt_self hd_units rfl rfl rfl (by decide) (by decide) (by decide)
      simp [mkRangeSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode, hco2,
        UserBytecode.WerkzeugRange.code_0, hga, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
  have s13 : StepsTo wProg wOM 1 (mkRangeSt rt f0 3 13 [.str units]) (mkRangeSt rt f0 13 14 [.str "bytes", .str units]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_const_step wProg wOM _ { op := .LOAD_CONST, arg := 1 } UserBytecode.WerkzeugRange.code_0 (.str "bytes") (hf2 rfl) rfl hco2 rfl ctx
  have s14 : StepsTo wProg wOM 1 (mkRangeSt rt f0 13 14 [.str "bytes", .str units]) (mkRangeSt rt f0 14 16 [.bool (units != "bytes")]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .COMPARE_OP, arg := 119 } (hf2 rfl) rfl]
      have hc := w_cmp_str_ne wProg ctx rt units "bytes"
      simp [mkRangeSt, execOp, COMPARE_OP, _SPECIALIZE_COMPARE_OP, _COMPARE_OP, hc, w_law.true_bool, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
  have j16 := w_step_pjit rt f0 (units != "bytes") 31 14 16 [] rfl rfl
  have hpfx := s0.trans (s2.trans (s3.trans (s13.trans (s14.trans j16))))
  by_cases hu : (units != "bytes") = true
  · refine ⟨.none, { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 }, ?_, ?_⟩
    · rw [hentry]
      obtain ⟨rem, rfl⟩ : ∃ rem, fuel = 6 + rem := ⟨fuel - 6, by omega⟩
      rw [hpfx rem]; simp [hu]
      exact hret_none f0 16 rem (by omega)
    · simp [rangeForLength, hu]
  · have huF : (units != "bytes") = false := by simp [hu]
    have s19 : StepsTo wProg wOM 1 (mkRangeSt rt f0 16 19 []) (mkRangeSt rt f0 19 20 [lV]) :=
      StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 1 } lV (hf2 rfl) (Or.inr rfl) rfl (optIntToVal_ne_null length) ctx
    have j20 := w_step_pjin rt f0 lV 27 19 20 [] rfl rfl
    cases length with
    | none =>
      refine ⟨.none, { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 }, ?_, ?_⟩
      · rw [hentry]
        obtain ⟨rem, rfl⟩ : ∃ rem, fuel = 8 + rem := ⟨fuel - 8, by omega⟩
        rw [show 8 + rem = 6 + (2 + rem) by omega, hpfx (2 + rem)]; simp [huF]
        rw [(s19.trans j20) rem]; simp [lV, optIntToVal]
        exact hret_none f0 20 rem (by omega)
      · simp [rangeForLength, huF]
    | some l =>
      have l23 : StepsTo wProg wOM 1 (mkRangeSt rt f0 20 23 []) (mkRangeSt rt f0 23 28 [.null, .builtin "len"]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_GLOBAL, arg := 3 } (hf2 rfl) rfl]
          have hg_d : isExactDict (.ref 1) rt = .ok true rt := by simp [isExactDict, getObj, hrt_1, bind, EStateM.bind, pure, EStateM.pure]
          have hb_d : isExactDict (.ref 0) rt = .ok true rt := by simp [isExactDict, getObj, hrt_0, bind, EStateM.bind, pure, EStateM.pure]
          simp [mkRangeSt, execOp, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL, _PUSH_NULL_CONDITIONAL,
            loadGlobal, optItem, hg_d, hb_d, hd_g_len, hd_len, getName, getCode, getFrame, hco2,
            UserBytecode.WerkzeugRange.code_0, beginInstr,
            PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
            afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
      have l28 : StepsTo wProg wOM 1 (mkRangeSt rt f0 23 28 [.null, .builtin "len"]) (mkRangeSt rt f0 28 29 [.ref selfAddr, .null, .builtin "len"]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 0 } (.ref selfAddr) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
      have l29 : StepsTo wProg wOM 1 (mkRangeSt rt f0 28 29 [.ref selfAddr, .null, .builtin "len"]) (mkRangeSt rt f0 29 39 [.ref 6, .null, .builtin "len"]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_ATTR, arg := 4 } (hf2 rfl) rfl]
          have hga := w_inst_getAttr wProg ctx rt selfAddr 5 "Range" "ranges" (.ref 6) hrt_self hd_ranges rfl rfl rfl (by decide) (by decide) (by decide)
          simp [mkRangeSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode, hco2,
            UserBytecode.WerkzeugRange.code_0, hga, beginInstr,
            PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
            afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
      have c39 : StepsTo wProg wOM 1 (mkRangeSt rt f0 29 39 [.ref 6, .null, .builtin "len"]) (mkRangeSt rt f0 39 43 [.int ranges.length]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .CALL, arg := 1 } (hf2 rfl) rfl]
          have hln := w_len_list wProg ctx rt 6 _ hrt_6
          simp [mkRangeSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
            _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd, hpend, methodParts, isFunction, withSelf, hln,
            beginInstr, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
            afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl, show instrSize Op.LOAD_ATTR = 10 from rfl, show instrSize Op.COMPARE_OP = 2 from rfl, show instrSize Op.LOAD_GLOBAL = 5 from rfl, show instrSize Op.CALL = 4 from rfl, show instrSize Op.TO_BOOL = 4 from rfl, show instrSize Op.BUILD_TUPLE = 1 from rfl, show instrSize Op.BINARY_OP = 6 from rfl, show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl, show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, show instrSize Op.PUSH_NULL = 1 from rfl]
      have l43 : StepsTo wProg wOM 1 (mkRangeSt rt f0 39 43 [.int ranges.length]) (mkRangeSt rt f0 43 44 [.int 1, .int ranges.length]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          simpa [mkRangeSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using RomiPy.load_small_int_step wProg wOM _ { op := .LOAD_SMALL_INT, arg := 1 } (hf2 rfl) rfl ctx
      have cmp44 : StepsTo wProg wOM 1 (mkRangeSt rt f0 43 44 [.int 1, .int ranges.length]) (mkRangeSt rt f0 44 46 [.bool (!decide (ranges.length = 1))]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          have h := RomiPy.compare_op_int_step wProg wOM w_law (mkRangeSt rt f0 43 44 [.int 1, .int ranges.length]) { op := .COMPARE_OP, arg := 119 } ranges.length 1 [] (hf2 rfl) rfl rfl (by decide) ctx
          have hcast : (↑ranges.length : Int) = 1 ↔ ranges.length = 1 := by omega
          simpa [mkRangeSt, hcast, show instrSize Op.COMPARE_OP = 2 from rfl] using h
      have j46 := w_step_pjif rt f0 (!decide (ranges.length = 1)) 3 44 46 [] rfl rfl
      have hlen_blk := s19.trans (j20.trans (l23.trans (l28.trans (l29.trans (c39.trans (l43.trans (cmp44.trans j46)))))))
      by_cases h1 : ranges.length = 1
      · rcases ranges with _ | ⟨⟨start0, end0⟩, _ | _⟩
        · simp at h1
        · -- Single range `[(start0, end0)]` with `units == "bytes"` and `length = some l`!
          have hrt_7 : rt.heap[7]? = some (.tuple #[.int start0, optIntToVal end0]) := rfl
          have hrt_6_one : rt.heap[6]? = some (.list #[.ref 7]) := rfl
          let e0V := optIntToVal end0
          let rtU : Rt := { rt with heap := rt.heap.push (.tupleIter none 2) }
          have hpendU : rtU.pendingExc = .null := hpend
          have hrtU_0 : rtU.heap[0]? = rt.heap[0]? := by
            show (rt.heap.push _)[0]? = _; rw [Array.getElem?_push, if_neg (by dsimp [rt, rt0, mkWerkzeugRt]; simp)]
          have hrtU_1 : rtU.heap[1]? = rt.heap[1]? := by
            show (rt.heap.push _)[1]? = _; rw [Array.getElem?_push, if_neg (by dsimp [rt, rt0, mkWerkzeugRt]; simp)]
          have hrtU_2 : rtU.heap[2]? = rt.heap[2]? := by
            show (rt.heap.push _)[2]? = _; rw [Array.getElem?_push, if_neg (by dsimp [rt, rt0, mkWerkzeugRt]; simp)]
          have hrtU_3 : rtU.heap[3]? = rt.heap[3]? := by
            show (rt.heap.push _)[3]? = _; rw [Array.getElem?_push, if_neg (by dsimp [rt, rt0, mkWerkzeugRt]; simp)]
          have hrtU_4 : rtU.heap[4]? = rt.heap[4]? := by
            show (rt.heap.push _)[4]? = _; rw [Array.getElem?_push, if_neg (by dsimp [rt, rt0, mkWerkzeugRt]; simp)]
          have hrtU_0' := hrtU_0.trans hrt_0
          have hrtU_1' := hrtU_1.trans hrt_1
          have hrtU_2' := hrtU_2.trans hrt_2
          have hrtU_3' := hrtU_3.trans hrt_3
          have hrtU_4' := hrtU_4.trans hrt_4
          have hdU_http : dictGetStr (.ref 1) "http" rtU = .ok (some (.ref 4)) rtU :=
            w_dictGetStr_at 1 _ "http" (.ref 4) rtU 0 rfl hrtU_1' (by intro j hj; omega)
          have hdU_ibv : dictGetStr (.ref 3) "is_byte_range_valid" rtU = .ok (some (.ref 2)) rtU :=
            w_dictGetStr_at 3 _ "is_byte_range_valid" (.ref 2) rtU 0 rfl hrtU_3' (by intro j hj; omega)
          have hdU_g_min : dictGetStr (.ref 1) "min" rtU = .ok none rtU :=
            w_dictGetStr_none 1 _ "min" rtU hrtU_1' (by intro j hj; match j, hj with | 0, _ => decide)
          have hdU_min : dictGetStr (.ref 0) "min" rtU = .ok (some (.builtin "min")) rtU :=
            w_dictGetStr_at 0 _ "min" (.builtin "min") rtU 1 rfl hrtU_0' (by intro j hj; match j, hj with | 0, _ => decide)
          have r51 : StepsTo wProg wOM 1 (mkRangeSt rt f0 46 51 []) (mkRangeSt rt f0 51 52 [.ref selfAddr]) :=
            StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 0 } (.ref selfAddr) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
          have r52 : StepsTo wProg wOM 1 (mkRangeSt rt f0 51 52 [.ref selfAddr]) (mkRangeSt rt f0 52 62 [.ref 6]) :=
            StepsTo.single _ _ _ _ fun ctx => by
              rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_ATTR, arg := 4 } (hf2 rfl) rfl]
              have hga := w_inst_getAttr wProg ctx rt selfAddr 5 "Range" "ranges" (.ref 6) hrt_self hd_ranges rfl rfl rfl (by decide) (by decide) (by decide)
              simp [mkRangeSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode, hco2,
                UserBytecode.WerkzeugRange.code_0, hga, beginInstr,
                PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_ATTR = 10 from rfl]
          have r62 : StepsTo wProg wOM 1 (mkRangeSt rt f0 52 62 [.ref 6]) (mkRangeSt rt f0 62 63 [.int 0, .ref 6]) :=
            StepsTo.single _ _ _ _ fun ctx => by
              simpa [mkRangeSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using RomiPy.load_small_int_step wProg wOM _ { op := .LOAD_SMALL_INT, arg := 0 } (hf2 rfl) rfl ctx
          have r63 : StepsTo wProg wOM 1 (mkRangeSt rt f0 62 63 [.int 0, .ref 6]) (mkRangeSt rt f0 63 69 [.ref 7]) :=
            StepsTo.single _ _ _ _ fun ctx => by
              rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .BINARY_OP, arg := 26 } (hf2 rfl) rfl]
              have hg0 := w_list_get0 wProg ctx rt 6 (.ref 7) hrt_6_one
              simp [mkRangeSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hg0, beginInstr,
                PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.BINARY_OP = 6 from rfl]
          have r69 : StepsTo wProg wOM 1 (mkRangeSt rt f0 63 69 [.ref 7]) (mkRangeSt rtU f0 69 71 [.int start0, e0V]) :=
            StepsTo.single _ _ _ _ fun ctx => by
              rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .UNPACK_SEQUENCE, arg := 2 } (hf2 rfl) rfl]
              have hu7 := w_unpack_tuple2 wProg ctx rt 7 (.int start0) e0V hrt_7
              simp [mkRangeSt, execOp, UNPACK_SEQUENCE, _SPECIALIZE_UNPACK_SEQUENCE, _UNPACK_SEQUENCE,
                hu7, rtU, beginInstr,
                PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.UNPACK_SEQUENCE = 2 from rfl]
          have r71 : StepsTo wProg wOM 1 (mkRangeSt rtU f0 69 71 [.int start0, e0V])
              (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, e0V] 71 72 []) :=
            StepsTo.single _ _ _ _ fun ctx => by
              rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .STORE_FAST_STORE_FAST, arg := 35 } (hf2 rfl) rfl]
              simp [mkRangeSt, execOp, STORE_FAST_STORE_FAST, setLocal, beginInstr,
                PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                afterInstr, bind, EStateM.bind, pure, EStateM.pure,
                show instrSize Op.STORE_FAST_STORE_FAST = 1 from rfl, f0, lV, optIntToVal]
          have r72 : StepsTo wProg wOM 1
              (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, e0V] 71 72 [])
              (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, e0V] 72 73 [e0V]) :=
            StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 3 } e0V (hf2 rfl) (Or.inr rfl) rfl (optIntToVal_ne_null end0) ctx
          have j73 := w_step_pjinn rtU #[.ref selfAddr, .int l, .int start0, e0V] e0V 18 72 73 [] rfl rfl
          have hunp := r51.trans (r52.trans (r62.trans (r63.trans (r69.trans (r71.trans (r72.trans j73))))))
          -- Continuation from pc = 93 with resolved `(s, e)` in `fast[2], fast[3]`
          have hfrom93 : ∀ (s e : Int) (ip93 k93 : Nat), 50 ≤ k93 →
              ∃ (res : Val) (rt' : Rt),
                runLoop wProg wOM k93 (mkRangeSt rtU #[.ref selfAddr, .int l, .int s, .int e] ip93 93 []) = .ok res rt' ∧
                match (if isByteRangeValid (some s) (some e) (some l) then some (s, min e l) else none) with
                | none => res = .none
                | some (a, b) => ∃ ptr, res = .ref ptr ∧ rt'.heap[ptr]? = some (.tuple #[.int a, .int b]) := by
            intro s e ip93 k93 hk93
            let fS : Array Val := #[.ref selfAddr, .int l, .int s, .int e]
            have c93 : StepsTo wProg wOM 1 (mkRangeSt rtU fS ip93 93 []) (mkRangeSt rtU fS 93 98 [.ref 4]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_GLOBAL, arg := 6 } (hf2 rfl) rfl]
                have hg_d : isExactDict (.ref 1) rtU = .ok true rtU := by simp [isExactDict, getObj, hrtU_1', bind, EStateM.bind, pure, EStateM.pure]
                simp [mkRangeSt, execOp, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL, _PUSH_NULL_CONDITIONAL,
                  loadGlobal, optItem, hg_d, hdU_http, getName, getCode, getFrame, hco2,
                  UserBytecode.WerkzeugRange.code_0, beginInstr,
                  PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_GLOBAL = 5 from rfl]
            have c98 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 93 98 [.ref 4]) (mkRangeSt rtU fS 98 108 [.ref 2]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_ATTR, arg := 8 } (hf2 rfl) rfl]
                have hga := w_mod_getAttr wProg ctx rtU 4 3 "http" "is_byte_range_valid" (.ref 2) hrtU_4' hdU_ibv (by decide)
                simp [mkRangeSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode, hco2,
                  UserBytecode.WerkzeugRange.code_0, hga, beginInstr,
                  PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_ATTR = 10 from rfl]
            have c108 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 98 108 [.ref 2]) (mkRangeSt rtU fS 108 109 [.null, .ref 2]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .PUSH_NULL, arg := 0 } (hf2 rfl) rfl]
                simp [mkRangeSt, execOp, PUSH_NULL, beginInstr,
                  PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.PUSH_NULL = 1 from rfl]
            have c109 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 108 109 [.null, .ref 2]) (mkRangeSt rtU fS 109 110 [.int e, .int s, .null, .ref 2]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 35 } (hf2 rfl) rfl]
                simp [mkRangeSt, execOp, LOAD_FAST_BORROW_LOAD_FAST_BORROW, getLocal, beginInstr,
                  PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure,
                  show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, fS]
            have c110 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 109 110 [.int e, .int s, .null, .ref 2]) (mkRangeSt rtU fS 110 111 [.int l, .int e, .int s, .null, .ref 2]) :=
              StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 1 } (.int l) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
            -- Real nested `CALL 3` dispatching into `code := 3` (`WerkzeugHttp.code_0`)!
            let callerFrame : Frame :=
              { code := 2, funcobj := .none, globals := .ref 1, builtins := .ref 0,
                locals := .null, instrPtr := 111, returnOffset := 4,
                fast := fS, stack := [], owner := .thread }
            let rtInner : Rt := { rtU with pyRecursionRemaining := rtU.pyRecursionRemaining - 1 }
            have hrec1 : 0 < rtU.pyRecursionRemaining := by
              dsimp only [rtU, rt, rt0, mkWerkzeugRt]; decide
            have hrec_back : rtInner.pyRecursionRemaining + 1 = rtU.pyRecursionRemaining := by
              dsimp only [rtInner, rtU, rt, rt0, mkWerkzeugRt]; decide
            have hrt_restore : ({ rtInner with pyRecursionRemaining := rtInner.pyRecursionRemaining + 1 } : Rt) = rtU := by
              dsimp only [rtInner]; rw [hrec_back]
            have hnr : ¬(rtU.pyRecursionRemaining ≤ 0) := by omega
            have c111 : StepsTo wProg wOM 1
                (mkRangeSt rtU fS 110 111 [.int l, .int e, .int s, .null, .ref 2])
                (mkHttpStGen (.ref 2) 3 (.ref 1) (.ref 0) [callerFrame, entryFrame] rtInner (.int s) (.int e) (.int l) 0 0 []) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .CALL, arg := 3 } (hf2 rfl) rfl]
                have hget2 : getObj 2 rtU = .ok (.func { code := 3, globals := .ref 1, builtins := .ref 0, name := "is_byte_range_valid", qualname := "is_byte_range_valid" }) rtU := by
                  simp [getObj, hrtU_2']
                simp [mkRangeSt, mkHttpStGen, callerFrame, rtInner, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
                  methodParts, isFunction, withSelf, pushInit, pushInitV, getFunc, getCodeR, hco3, hget2,
                  UserBytecode.WerkzeugHttp.code_0, localsFor, framePushAndInit, frameInitialize, initializeLocals, kwHooksOf, setReturnOffset,
                  flagSet, coOptimized, coVarargs, coVarkeywords, bindKeywords, defaultsFill, kwonlyStage,
                  modifyFrame, setNext, getFrame, tryExc, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw,
                  dispatchInlined, enterFrame, startFrame, enterRecursivePy, hnr, beginInstr,
                  PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.CALL = 4 from rfl, List.range_succ]
                rfl
            -- Run `WerkzeugHttp.code_0` to its `RETURN_VALUE`, then return back into `WerkzeugRange.code_0` at `next = 115` with `returnOffset := 4`!
            obtain ⟨hsteps, hip, hretIp, hret, hhttp, hle30⟩ :=
              isByteRangeValid_to_ret (fo := .ref 2) wProg 3 hco3 (.ref 1) (.ref 0) [callerFrame, entryFrame] (some s) (some e) (some l) rtInner hpendU
            have hret_back : StepsTo wProg wOM 1
                (mkHttpStGen (.ref 2) 3 (.ref 1) (.ref 0) [callerFrame, entryFrame] rtInner (.int s) (.int e) (.int l) hip hretIp [.bool (isByteRangeValid (some s) (some e) (some l))])
                (mkRangeSt rtU fS 111 115 [.bool (isByteRangeValid (some s) (some e) (some l))] 4) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .RETURN_VALUE, arg := 0 } hret rfl]
                simp [mkHttpStGen, mkRangeSt, callerFrame, execOp, RETURN_VALUE, popToPrevious,
                  frameClearAndPop, leaveRecursivePy, hrt_restore, loadIp, getFrame, beginInstr,
                  popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure]
            have t115 : StepsTo wProg wOM 1
                (mkRangeSt rtU fS 111 115 [.bool (isByteRangeValid (some s) (some e) (some l))] 4)
                (mkRangeSt rtU fS 115 119 [.bool (isByteRangeValid (some s) (some e) (some l))] 4) :=
              StepsTo.single _ _ _ _ fun ctx => by
                rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .TO_BOOL, arg := 0 } (hf2 rfl) rfl]
                simp [mkRangeSt, execOp, TO_BOOL, _SPECIALIZE_TO_BOOL, _TO_BOOL, w_law.true_bool, beginInstr,
                  PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                  afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.TO_BOOL = 4 from rfl]
            have j119 := w_step_pjif rtU fS (isByteRangeValid (some s) (some e) (some l)) 14 115 119 [] rfl rfl 4
            have hcall_blk := c93.trans (c98.trans (c108.trans (c109.trans (c110.trans (c111.trans (hhttp.trans (hret_back.trans (t115.trans j119))))))))
            cases hv : isByteRangeValid (some s) (some e) (some l)
            · refine ⟨.none, { rtU with pyRecursionRemaining := rtU.pyRecursionRemaining + 1 }, ?_, ?_⟩
              · obtain ⟨kr, rfl⟩ : ∃ kr, k93 = (1 + (1 + (1 + (1 + (1 + (1 + (hsteps + (1 + (1 + 1))))))))) + (1 + (kr + 2)) :=
                  ⟨k93 - hsteps - 12, by omega⟩
                rw [hcall_blk (1 + (kr + 2))]; simp [hv]
                have l135 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 119 135 [] 4) (mkRangeSt rtU fS 135 136 [.none] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => by
                    rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 7 } (hf2 rfl) rfl]
                    simp [mkRangeSt, execOp, LOAD_COMMON_CONSTANT, beginInstr,
                      PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                      afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl]
                rw [l135 (kr + 2)]
                exact RomiPy.return_value_top wProg wOM kr _ .none [] _ { op := .RETURN_VALUE, arg := 0 } rfl (hf2 rfl) rfl rfl rfl rfl rfl
              · simp
            · let tupAddr := rtU.heap.size
              let rtTup : Rt := { rtU with heap := rtU.heap.push (.tuple #[.int s, .int (min e l)]) }
              have htup_get : rtTup.heap[tupAddr]? = some (.tuple #[.int s, .int (min e l)]) := by
                change (rtU.heap.push _)[rtU.heap.size]? = _; rw [Array.getElem?_push]; simp
              refine ⟨.ref tupAddr, { rtTup with pyRecursionRemaining := rtTup.pyRecursionRemaining + 1 }, ?_, ?_⟩
              · have m122 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 119 122 [] 4) (mkRangeSt rtU fS 122 123 [.int s] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 2 } (.int s) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
                have m123 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 122 123 [.int s] 4) (mkRangeSt rtU fS 123 128 [.null, .builtin "min", .int s] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => by
                    rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_GLOBAL, arg := 11 } (hf2 rfl) rfl]
                    have hg_d : isExactDict (.ref 1) rtU = .ok true rtU := by simp [isExactDict, getObj, hrtU_1', bind, EStateM.bind, pure, EStateM.pure]
                    have hb_d : isExactDict (.ref 0) rtU = .ok true rtU := by simp [isExactDict, getObj, hrtU_0', bind, EStateM.bind, pure, EStateM.pure]
                    simp [mkRangeSt, execOp, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL, _PUSH_NULL_CONDITIONAL,
                      loadGlobal, optItem, hg_d, hb_d, hdU_g_min, hdU_min, getName, getCode, getFrame, hco2,
                      UserBytecode.WerkzeugRange.code_0, beginInstr,
                      PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                      afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_GLOBAL = 5 from rfl]
                have m128 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 123 128 [.null, .builtin "min", .int s] 4) (mkRangeSt rtU fS 128 129 [.int l, .int e, .null, .builtin "min", .int s] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => by
                    rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 49 } (hf2 rfl) rfl]
                    simp [mkRangeSt, execOp, LOAD_FAST_BORROW_LOAD_FAST_BORROW, getLocal, beginInstr,
                      PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                      afterInstr, bind, EStateM.bind, pure, EStateM.pure,
                      show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl, fS]
                have m129 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 128 129 [.int l, .int e, .null, .builtin "min", .int s] 4) (mkRangeSt rtU fS 129 133 [.int (min e l), .int s] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => by
                    rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .CALL, arg := 2 } (hf2 rfl) rfl]
                    have hmn := w_min_int wProg ctx rtU e l
                    simp [mkRangeSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
                      _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd, hpendU, methodParts, isFunction, withSelf, hmn,
                      beginInstr, PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                      afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.CALL = 4 from rfl]
                have m133 : StepsTo wProg wOM 1 (mkRangeSt rtU fS 129 133 [.int (min e l), .int s] 4) (mkRangeSt rtTup fS 133 134 [.ref tupAddr] 4) :=
                  StepsTo.single _ _ _ _ fun ctx => by
                    rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .BUILD_TUPLE, arg := 2 } (hf2 rfl) rfl]
                    simp [mkRangeSt, execOp, BUILD_TUPLE, mkTuple, alloc, rtTup, tupAddr, beginInstr,
                      PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                      afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.BUILD_TUPLE = 1 from rfl]
                have hmin_blk := m122.trans (m123.trans (m128.trans (m129.trans m133)))
                obtain ⟨kr, rfl⟩ : ∃ kr, k93 = (1 + (1 + (1 + (1 + (1 + (1 + (hsteps + (1 + (1 + 1))))))))) + (5 + (kr + 2)) :=
                  ⟨k93 - hsteps - 16, by omega⟩
                rw [hcall_blk (5 + (kr + 2))]; simp [hv]
                rw [hmin_blk (kr + 2)]
                exact RomiPy.return_value_top wProg wOM kr _ (.ref tupAddr) [] _ { op := .RETURN_VALUE, arg := 0 } rfl (hf2 rfl) rfl rfl rfl rfl rfl
              · exact ⟨tupAddr, rfl, htup_get⟩
          cases end0 with
          | some e0 =>
            obtain ⟨k93, rfl⟩ : ∃ k93, fuel = 6 + (9 + (8 + k93)) := ⟨fuel - 23, by omega⟩
            obtain ⟨res, rt', heval, hpost⟩ := hfrom93 start0 e0 73 k93 (by omega)
            refine ⟨res, rt', ?_, ?_⟩
            · rw [hentry, hpfx _]; simp [huF]
              rw [hlen_blk _]; simp [h1]
              rw [hunp k93]; simp [e0V, optIntToVal]
              exact heval
            · simpa [rangeForLength, huF] using hpost
          | none =>
            have n76 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .none] 73 76 [])
                (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .none] 76 77 [.int l]) :=
              StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST, arg := 1 } (.int l) (hf2 rfl) (Or.inl rfl) rfl rfl ctx
            have n77 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .none] 76 77 [.int l])
                (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 77 78 []) :=
              StepsTo.single _ _ _ _ fun ctx => by
                have hset : (#[.ref selfAddr, .int l, .int start0, .none] : Array Val).setIfInBounds 3 (.int l) =
                    #[.ref selfAddr, .int l, .int start0, .int l] := rfl
                have hstep := RomiPy.store_fast_step wProg wOM (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .none] 76 77 [.int l]) { op := .STORE_FAST, arg := 3 } (.int l) [] (hf2 rfl) rfl rfl (by simp [mkRangeSt]) ctx
                simp only [mkRangeSt, show instrSize Op.STORE_FAST = 1 from rfl] at hstep
                rw [hset] at hstep
                exact hstep
            have n78 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 77 78 [])
                (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 78 79 [.int start0]) :=
              StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step wProg wOM _ { op := .LOAD_FAST_BORROW, arg := 2 } (.int start0) (hf2 rfl) (Or.inr rfl) rfl rfl ctx
            have n79 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 78 79 [.int start0])
                (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 79 80 [.int 0, .int start0]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                simpa [mkRangeSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using RomiPy.load_small_int_step wProg wOM _ { op := .LOAD_SMALL_INT, arg := 0 } (hf2 rfl) rfl ctx
            have n80 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 79 80 [.int 0, .int start0])
                (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 80 82 [.bool (decide (start0 < 0))]) :=
              StepsTo.single _ _ _ _ fun ctx => by
                simpa [mkRangeSt, show instrSize Op.COMPARE_OP = 2 from rfl] using RomiPy.compare_op_int_step wProg wOM w_law _ { op := .COMPARE_OP, arg := 18 } start0 0 [] (hf2 rfl) rfl rfl (by decide) ctx
            have j82 := w_step_pjif rtU #[.ref selfAddr, .int l, .int start0, .int l] (decide (start0 < 0)) 9 80 82 [] rfl rfl
            have hneg := n76.trans (n77.trans (n78.trans (n79.trans (n80.trans j82))))
            by_cases hlt0 : start0 < 0
            · have hd0 : decide (start0 < 0) = true := decide_eq_true hlt0
              have a85 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 82 85 [])
                  (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 85 86 [.int l, .int start0]) :=
                StepsTo.single _ _ _ _ fun ctx => by
                  rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .LOAD_FAST_BORROW_LOAD_FAST_BORROW, arg := 33 } (hf2 rfl) rfl]
                  simp [mkRangeSt, execOp, LOAD_FAST_BORROW_LOAD_FAST_BORROW, getLocal, beginInstr,
                    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
                    afterInstr, bind, EStateM.bind, pure, EStateM.pure,
                    show instrSize Op.LOAD_FAST_BORROW_LOAD_FAST_BORROW = 1 from rfl]
              have a86 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 85 86 [.int l, .int start0])
                  (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 86 92 [.int (start0 + l)]) :=
                StepsTo.single _ _ _ _ fun ctx => by
                  rw [RomiPy.stepInstr_fetch wProg wOM ctx _ { op := .BINARY_OP, arg := 13 } (hf2 rfl) rfl]
                  have ha := w_int_add wProg ctx rtU start0 l
                  simp [mkRangeSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, ha, beginInstr,
                    PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
                    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.BINARY_OP = 6 from rfl]
              have a92 : StepsTo wProg wOM 1 (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 86 92 [.int (start0 + l)])
                  (mkRangeSt rtU #[.ref selfAddr, .int l, .int (start0 + l), .int l] 92 93 []) :=
                StepsTo.single _ _ _ _ fun ctx => by
                  have hset : (#[.ref selfAddr, .int l, .int start0, .int l] : Array Val).setIfInBounds 2 (.int (start0 + l)) =
                      #[.ref selfAddr, .int l, .int (start0 + l), .int l] := rfl
                  have hstep := RomiPy.store_fast_step wProg wOM (mkRangeSt rtU #[.ref selfAddr, .int l, .int start0, .int l] 86 92 [.int (start0 + l)]) { op := .STORE_FAST, arg := 2 } (.int (start0 + l)) [] (hf2 rfl) rfl rfl (by simp [mkRangeSt]) ctx
                  simp only [mkRangeSt, show instrSize Op.STORE_FAST = 1 from rfl] at hstep
                  rw [hset] at hstep
                  exact hstep
              obtain ⟨k93, rfl⟩ : ∃ k93, fuel = 6 + (9 + (8 + (6 + (3 + k93)))) := ⟨fuel - 32, by omega⟩
              obtain ⟨res, rt', heval, hpost⟩ := hfrom93 (start0 + l) l 92 k93 (by omega)
              refine ⟨res, rt', ?_, ?_⟩
              · rw [hentry, hpfx _]; simp [huF]
                rw [hlen_blk _]; simp [h1]
                rw [hunp _]; simp [e0V, optIntToVal]
                rw [hneg _]; simp [hd0]
                rw [(a85.trans (a86.trans a92)) k93]
                exact heval
              · simpa [rangeForLength, huF, hlt0] using hpost
            · have hd0 : decide (start0 < 0) = false := decide_eq_false hlt0
              obtain ⟨k93, rfl⟩ : ∃ k93, fuel = 6 + (9 + (8 + (6 + k93))) := ⟨fuel - 29, by omega⟩
              obtain ⟨res, rt', heval, hpost⟩ := hfrom93 start0 l 82 k93 (by omega)
              refine ⟨res, rt', ?_, ?_⟩
              · rw [hentry, hpfx _]; simp [huF]
                rw [hlen_blk _]; simp [h1]
                rw [hunp _]; simp [e0V, optIntToVal]
                rw [hneg k93]; simp [hd0]
                exact heval
              · simpa [rangeForLength, huF, hlt0] using hpost
        · simp at h1
      · refine ⟨.none, { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 }, ?_, ?_⟩
        · rw [hentry]
          obtain ⟨rem, rfl⟩ : ∃ rem, fuel = 6 + (9 + rem) := ⟨fuel - 15, by omega⟩
          rw [hpfx _]; simp [huF]
          rw [hlen_blk rem]; simp [h1]
          exact hret_none f0 46 rem (by omega)
        · cases ranges with
          | nil => simp [rangeForLength, huF]
          | cons p ps =>
            cases ps with
            | nil => simp at h1
            | cons _ _ => simp [rangeForLength, huF]

end UserModels.WerkzeugRefined
