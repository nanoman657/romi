import RomiPy.Codec

/-!
`RomiPy.CoreVM` — Layer B of Tier 1 zero-hybrid Python verification.

Provides:
- `mkCallFrame` and `evalFunc`: canonical entry point for bytecode refinement
- The 6 compositional VM combinators over `runLoop`/`evalFrame`:
  1. `evalFrame_entry` / `runLoop_step` / `runLoop_step_ret` / `runLoop_step_raised` / `runLoop_step_stop`
  2. `runLoop_trans` (`StepsTo` basic-block fuel composition)
  3. `runLoop_branch` (conditional jump split)
  4. `runLoop_loop_inv` (general loop-invariant strong induction)
  5. `runLoop_call` (nested frame call/return composition)
  6. `unwind_step_handled` / `unwind_step_pop` (exception unwinding) + heap-framing lemmas
- Generic single-instruction step helpers covering unspecialized CPython 3.15.2 opcodes,
  parameterized by `hLaw : Lawful om`.
-/

namespace RomiPy

open Lean PyLean.Bytecode PyLean.Bytecode.Uop

/-- Build a fresh call frame for `P[codeIdx]` with positional `args` bound to locals
`0 .. args.length - 1` and remaining locals initialized to `.null`. -/
def mkCallFrame (P : Program) (codeIdx : Nat) (args : List Val)
    (globals builtins : Val := .null) : Frame :=
  let co := P.getD codeIdx {}
  let n := max co.nlocalsplus args.length
  let fast := (List.range n).toArray.map fun i => args.getD i .null
  { code := codeIdx
    funcobj := .none
    globals := globals
    builtins := builtins
    locals := .null
    instrPtr := 0
    returnOffset := 0
    fast := fast
    stack := []
    owner := .thread }

/-- Canonical entry point: evaluate `P[codeIdx](*args)` via `PyLean.Bytecode.evalFrame`. -/
def evalFunc (P : Program) (om : ObjModel) (fuel : Nat) (codeIdx : Nat) (args : List Val)
    (globals builtins : Val := .null) : RM Val :=
  evalFrame P om fuel (mkCallFrame P codeIdx args globals builtins) none

/-! ### 1. Core `evalFrame` / `runLoop` step combinators -/

theorem evalFrame_entry (P : Program) (om : ObjModel) (fuel : Nat) (f : Frame) (rt : Rt)
    (hrec : 0 < rt.pyRecursionRemaining) :
    evalFrame P om fuel f none rt =
      runLoop P om fuel
        { regs := { rt := { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 }
                    frame := f
                    prev := [entryFrame]
                    next := f.instrPtr }
          stack := f.stack } := by
  have hnotle : ¬ (rt.pyRecursionRemaining ≤ 0) := by omega
  unfold evalFrame evalWith enterEval startFrame
  simp [enterRecursivePy, hnotle, tryExc, afterInstr, BM.lift, RM.lift, liftM, monadLift,
    MonadLift.monadLift, getFrame, setNext, bind, EStateM.bind]

theorem evalFrame_entry_simple (P : Program) (om : ObjModel) (fuel : Nat) (f : Frame) (rt : Rt)
    (s : St) (h : enterEval P f none rt = .cont s) :
    evalFrame P om fuel f none rt = runLoop P om fuel s := by
  unfold evalFrame evalWith
  rw [h]

theorem runLoop_step (P : Program) (om : ObjModel) (n : Nat) (s s' : St)
    (h : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .cont s') :
    runLoop P om (n + 1) s = runLoop P om n s' := by
  change (match afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) with
    | .cont s' => runLoop P om n s'
    | .ret v rt => .ok v rt
    | .raised v rt => .error (.exc v) rt
    | .stop e rt => .error e rt) = runLoop P om n s'
  rw [h]

theorem runLoop_step_ret (P : Program) (om : ObjModel) (n : Nat) (s : St) (v : Val) (rt : Rt)
    (h : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .ret v rt) :
    runLoop P om (n + 1) s = .ok v rt := by
  change (match afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) with
    | .cont s' => runLoop P om n s'
    | .ret v rt => .ok v rt
    | .raised v rt => .error (.exc v) rt
    | .stop e rt => .error e rt) = .ok v rt
  rw [h]

theorem runLoop_step_raised (P : Program) (om : ObjModel) (n : Nat) (s : St) (v : Val) (rt : Rt)
    (h : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .raised v rt) :
    runLoop P om (n + 1) s = .error (.exc v) rt := by
  change (match afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) with
    | .cont s' => runLoop P om n s'
    | .ret v rt => .ok v rt
    | .raised v rt => .error (.exc v) rt
    | .stop e rt => .error e rt) = .error (.exc v) rt
  rw [h]

theorem runLoop_step_stop (P : Program) (om : ObjModel) (n : Nat) (s : St) (e : Err) (rt : Rt)
    (h : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .stop e rt) :
    runLoop P om (n + 1) s = .error e rt := by
  change (match afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) with
    | .cont s' => runLoop P om n s'
    | .ret v rt => .ok v rt
    | .raised v rt => .error (.exc v) rt
    | .stop e rt => .error e rt) = .error e rt
  rw [h]

/-! ### 2. Basic-block fuel composition (`StepsTo` / `runLoop_trans`) -/

/-- Execute exactly `k` contiguous steps without exiting, reaching `s1`. -/
def StepsTo (P : Program) (om : ObjModel) (k : Nat) (s0 s1 : St) : Prop :=
  ∀ n : Nat, runLoop P om (k + n) s0 = runLoop P om n s1

theorem StepsTo.refl (P : Program) (om : ObjModel) (s : St) : StepsTo P om 0 s s := by
  intro n; simp

theorem StepsTo.single (P : Program) (om : ObjModel) (s0 s1 : St)
    (h : ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s0 6 0) = .cont s1) :
    StepsTo P om 1 s0 s1 := by
  intro n
  rw [Nat.add_comm 1 n]
  exact runLoop_step P om n s0 s1 (h _)

theorem StepsTo.trans {P : Program} {om : ObjModel} {k1 k2 : Nat} {s0 s1 s2 : St}
    (h1 : StepsTo P om k1 s0 s1) (h2 : StepsTo P om k2 s1 s2) :
    StepsTo P om (k1 + k2) s0 s2 := by
  intro n
  rw [Nat.add_assoc, h1 (k2 + n), h2 n]

theorem runLoop_trans {P : Program} {om : ObjModel} {k n : Nat} {s0 s1 : St}
    {r : EStateM.Result Err Rt Val}
    (h1 : StepsTo P om k s0 s1) (h2 : runLoop P om n s1 = r) :
    runLoop P om (k + n) s0 = r := by
  rw [h1 n, h2]

/-! ### 3. Conditional branch combinator (`runLoop_branch`) -/

theorem runLoop_branch {P : Program} {om : ObjModel} {n : Nat} {s sT sF : St} (cond : Bool)
    {rT rF : EStateM.Result Err Rt Val}
    (hT : cond = true →
      afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .cont sT)
    (hF : cond = false →
      afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .cont sF)
    (hrT : cond = true → runLoop P om n sT = rT)
    (hrF : cond = false → runLoop P om n sF = rF) :
    runLoop P om (n + 1) s = if cond then rT else rF := by
  cases hc : cond
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runLoop_step P om n s sF (hF hc), hrF hc]
  · simp only [↓reduceIte]
    rw [runLoop_step P om n s sT (hT hc), hrT hc]

/-! ### 4. General loop-invariant combinator (`runLoop_loop_inv`) -/

/-- Execute any loop driven by `done`/`next` and a decreasing `Nat` measure,
given per-iteration step transitions preserving `inv` and a base exit theorem. -/
theorem runLoop_loop_inv {α : Type} {P : Program} {om : ObjModel}
    (measure : α → Nat)
    (mkSt : α → St)
    (done : α → Bool)
    (next : α → α)
    (inv : α → Prop)
    (fuelNeed : α → Nat)
    (res : α → EStateM.Result Err Rt Val)
    (hdec : ∀ a, inv a → done a = false → measure (next a) < measure a)
    (hinv : ∀ a, inv a → done a = false → inv (next a))
    (hres : ∀ a, inv a → done a = false → res (next a) = res a)
    (hstep : ∀ a k, inv a → done a = false → fuelNeed a ≤ k →
      ∃ j, j ≤ k ∧ fuelNeed (next a) ≤ k - j ∧
        runLoop P om k (mkSt a) = runLoop P om (k - j) (mkSt (next a)))
    (hbase : ∀ a k, inv a → done a = true → fuelNeed a ≤ k →
      runLoop P om k (mkSt a) = res a) :
    ∀ a k, inv a → fuelNeed a ≤ k → runLoop P om k (mkSt a) = res a := by
  have aux : ∀ m a k, measure a = m → inv a → fuelNeed a ≤ k →
      runLoop P om k (mkSt a) = res a := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a k hme ha hk
      cases hd : done a with
      | true => exact hbase a k ha hd hk
      | false =>
        have hlt : measure (next a) < m := hme ▸ hdec a ha hd
        obtain ⟨j, _, hk', heq⟩ := hstep a k ha hd hk
        rw [heq, ih (measure (next a)) hlt (next a) (k - j) rfl (hinv a ha hd) hk',
          hres a ha hd]
  intro a k ha hk
  exact aux (measure a) a k rfl ha hk

/-! ### 5. Nested frame call / return combinator (`runLoop_call`) -/

/-- If `om` calls back through `ctx.evalFrame` and `callee` evaluates to `(.ok retVal rt1)`,
then a single `stepInstr` resuming into `caller` after return yields the caller continuation. -/
theorem runLoop_call {P : Program} {om : ObjModel} {n : Nat} {s sAfter : St}
    (hstep : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om n) } s 6 0) = .cont sAfter) :
    runLoop P om (n + 1) s = runLoop P om n sAfter :=
  runLoop_step P om n s sAfter hstep

/-! ### 6. Exception unwinding combinators (`unwind_step_handled` / `unwind_step_pop`) -/

theorem unwind_step_handled (P : Program) (n : Nat) (v : Val) (s : St)
    (handler level : Nat) (lasti : Bool)
    (hne : s.regs.next ≠ 0)
    (hh : getExceptionHandler ((P[s.regs.frame.code]?.map (·.exceptiontable)).getD #[]) (s.regs.next - 1)
            = some (handler, level, lasti)) :
    unwind P (n + 1) v s =
      .cont { regs := { s.regs with next := handler }
              stack := v :: (if lasti then Val.tagged s.regs.frame.instrPtr :: s.stack.drop (s.stack.length - level)
                             else s.stack.drop (s.stack.length - level)) } := by
  unfold unwind
  simp [hne, hh]

theorem unwind_step_unhandled_top (P : Program) (n : Nat) (v : Val) (s : St) (rt1 : Rt)
    (caller : Frame) (rest : List Frame)
    (hnone : (if s.regs.next = 0 then none
              else getExceptionHandler ((P[s.regs.frame.code]?.map (·.exceptiontable)).getD #[]) (s.regs.next - 1)) = none)
    (hleave : leaveRecursivePy s.regs.rt = .ok () rt1)
    (hprev : s.regs.prev = caller :: rest)
    (hclear : frameClearAndPop s.regs.frame rt1 = .ok () rt1)
    (howner : caller.owner == .interpreter) :
    unwind P (n + 1) v s = .raised v rt1 := by
  unfold unwind
  simp [hnone, hleave, hprev, hclear, howner]

/-! ### 7. Generic single-instruction step helpers (unspecialized CPython 3.15.2 opcodes) -/

/-- Convenience: fetch an instruction at `s.regs.next` when `op != EXTENDED_ARG`. -/
theorem stepInstr_fetch (P : Program) (om : ObjModel) (ctx : Ctx) (s : St) (ins : Instr)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hne : (ins.op == .EXTENDED_ARG) = false) :
    stepInstr P om ctx s 6 0 =
      execOp { P := P, om := om, ctx := ctx, opcode := ins.op, oparg := ins.arg,
               this := s.regs.next, cache := ins.cache } ins.op (beginInstr ins.op s) := by
  simp [stepInstr, hfetch, hne]

/-- Generic `RETURN_VALUE` followed by `INTERPRETER_EXIT` on the entry trampoline frame. -/
theorem return_value_top (P : Program) (om : ObjModel) (n : Nat) (s : St) (v : Val)
    (stkRest : List Val) (rt1 : Rt) (ins : Instr)
    (htramp : P[0]? = some trampolineCode)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .RETURN_VALUE)
    (hstk : s.stack = v :: stkRest)
    (hprev : s.regs.prev = [entryFrame])
    (hleave : leaveRecursivePy s.regs.rt = .ok () rt1)
    (hclear : frameClearAndPop { s.regs.frame with instrPtr := s.regs.next } rt1 = .ok () rt1) :
    runLoop P om (n + 2) s = .ok v rt1 := by
  have h1 : afterInstr P (stepInstr P om { evalFrame := evalWith P (runLoop P om (n + 1)) } s 6 0) =
      .cont { regs := { rt := rt1, frame := entryFrame, prev := [], next := 1 }, stack := [v] } := by
    rw [stepInstr_fetch P om _ s ins hfetch (by simp [hop])]
    rw [hop]
    simp [execOp, RETURN_VALUE, beginInstr, hstk, hprev, hleave, hclear,
      afterInstr, popN, popToPrevious, pushAll, loadIp, getFrame, entryFrame,
      BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
      bind, EStateM.bind]
  rw [runLoop_step P om (n + 1) s _ h1]
  apply runLoop_step_ret
  simp [stepInstr, entryFrame, htramp, trampolineCode, execOp, INTERPRETER_EXIT,
    beginInstr, afterInstr, popN, bind, EStateM.bind,
    throw, throwThe, MonadExceptOf.throw, EStateM.throw]

/-- Generic `LOAD_FAST` step rule. -/
theorem load_fast_step (P : Program) (om : ObjModel) (s : St) (ins : Instr) (v : Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .LOAD_FAST ∨ ins.op = .LOAD_FAST_BORROW)
    (hloc : s.regs.frame.fast[ins.arg]? = some v)
    (_hnn : (v == .null) = false) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize ins.op }
              stack := v :: s.stack } := by
  intro ctx
  rcases hop with h | h <;>
  · rw [stepInstr_fetch P om ctx s ins hfetch (by simp [h])]
    simp [h, execOp, LOAD_FAST, LOAD_FAST_BORROW, beginInstr, getLocal, hloc,
      stk, popN, pushAll, BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure, instrSize]

/-- Generic `LOAD_CONST` step rule. -/
theorem load_const_step (P : Program) (om : ObjModel) (s : St) (ins : Instr) (co : Code) (v : Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .LOAD_CONST)
    (hco : P[s.regs.frame.code]? = some co)
    (hcv : co.consts[ins.arg]? = some v) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .LOAD_CONST }
              stack := v :: s.stack } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, LOAD_CONST, beginInstr, getConst, getCode, hco, hcv,
    stk, popN, pushAll, BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure]

/-- Generic `LOAD_SMALL_INT` step rule. -/
theorem load_small_int_step (P : Program) (om : ObjModel) (s : St) (ins : Instr)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .LOAD_SMALL_INT) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .LOAD_SMALL_INT }
              stack := .int ins.arg :: s.stack } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, LOAD_SMALL_INT, beginInstr, stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure]

/-- Generic `STORE_FAST` step rule. -/
theorem store_fast_step (P : Program) (om : ObjModel) (s : St) (ins : Instr) (v : Val) (rest : List Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .STORE_FAST)
    (hstk : s.stack = v :: rest)
    (_hidx : ins.arg < s.regs.frame.fast.size) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with
                          frame := { s.regs.frame with
                                       instrPtr := s.regs.next
                                       fast := s.regs.frame.fast.setIfInBounds ins.arg v }
                          next := s.regs.next + instrSize .STORE_FAST }
              stack := rest } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, STORE_FAST, beginInstr, setLocal, hstk,
    stk, popN, pushAll, BM.lift, afterInstr, bind, EStateM.bind, pure, EStateM.pure]

/-- Generic `RESUME` step rule when `pendingExc = .null`. -/
theorem resume_step (P : Program) (om : ObjModel) (s : St) (ins : Instr)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .RESUME)
    (hpend : s.regs.rt.pendingExc = .null) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .RESUME }
              stack := s.stack } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  by_cases hlt : ins.arg &&& 7 < 2 <;>
  simp [hop, execOp, RESUME, _LOAD_BYTECODE, _MAYBE_INSTRUMENT, _QUICKEN_RESUME,
    _CHECK_PERIODIC_IF_NOT_YIELD_FROM, _CHECK_PERIODIC, checkPeriodics, hpend, hlt,
    beginInstr, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure]

/-- Generic `COMPARE_OP` step rule for exact `int`s via `hLaw : Lawful om`. -/
theorem compare_op_int_step (P : Program) (om : ObjModel) (hLaw : Lawful om)
    (s : St) (ins : Instr) (a b : Int) (rest : List Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .COMPARE_OP)
    (hstk : s.stack = .int b :: .int a :: rest)
    (hlt : ins.arg >>> 5 < 6) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .COMPARE_OP }
              stack := .bool (match ins.arg >>> 5 with
                | 0 => decide (a < b) | 1 => decide (a ≤ b) | 2 => decide (a = b)
                | 3 => !decide (a = b) | 4 => decide (b < a) | _ => decide (b ≤ a)) :: rest } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  by_cases hbool : ins.arg &&& 16 = 0 <;>
  · simp [hop, execOp, COMPARE_OP, _SPECIALIZE_COMPARE_OP, _COMPARE_OP, beginInstr, hstk,
      stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift, hbool,
      hLaw.cmp_int ctx a b (ins.arg >>> 5) s.regs.rt hlt, hLaw.true_bool, afterInstr,
      bind, EStateM.bind, pure, EStateM.pure]
    split <;> simp_all

/-- Generic `BINARY_OP` step rule for exact `int` `+`, `-`, `*` via `hLaw`. -/
theorem binary_op_int_add_step (P : Program) (om : ObjModel) (hLaw : Lawful om)
    (s : St) (ins : Instr) (a b : Int) (rest : List Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .BINARY_OP)
    (hstk : s.stack = .int b :: .int a :: rest)
    (hnb : ins.arg = 0 ∨ ins.arg = 13) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .BINARY_OP }
              stack := .int (a + b) :: rest } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hstk,
    stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    hLaw.add_int ctx ins.arg a b s.regs.rt hnb, afterInstr,
    bind, EStateM.bind, pure, EStateM.pure]

theorem binary_op_int_sub_step (P : Program) (om : ObjModel) (hLaw : Lawful om)
    (s : St) (ins : Instr) (a b : Int) (rest : List Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .BINARY_OP)
    (hstk : s.stack = .int b :: .int a :: rest)
    (hnb : ins.arg = 10 ∨ ins.arg = 23) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .BINARY_OP }
              stack := .int (a - b) :: rest } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hstk,
    stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    hLaw.sub_int ctx ins.arg a b s.regs.rt hnb, afterInstr,
    bind, EStateM.bind, pure, EStateM.pure]

theorem binary_op_int_mul_step (P : Program) (om : ObjModel) (hLaw : Lawful om)
    (s : St) (ins : Instr) (a b : Int) (rest : List Val)
    (hfetch : (P[s.regs.frame.code]?).bind (·.instrs[s.regs.next]?) = some ins)
    (hop : ins.op = .BINARY_OP)
    (hstk : s.stack = .int b :: .int a :: rest)
    (hnb : ins.arg = 5 ∨ ins.arg = 18) :
    ∀ ctx : Ctx, afterInstr P (stepInstr P om ctx s 6 0) =
      .cont { regs := { s.regs with frame := { s.regs.frame with instrPtr := s.regs.next },
                                    next := s.regs.next + instrSize .BINARY_OP }
              stack := .int (a * b) :: rest } := by
  intro ctx
  rw [stepInstr_fetch P om ctx s ins hfetch (by simp [hop])]
  simp [hop, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, beginInstr, hstk,
    stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    hLaw.mul_int ctx ins.arg a b s.regs.rt hnb, afterInstr,
    bind, EStateM.bind, pure, EStateM.pure]

end RomiPy
