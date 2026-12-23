import RomiPy.CoreVM

/-!
`RomiPy.Tactic` — Lightweight symbolic-execution tactics (`py_step`, `py_run`) for
CPython 3.15.2 bytecode refinement proofs over `PyLean.Bytecode.runLoop`.
-/

namespace RomiPy

open Lean Elab Tactic PyLean.Bytecode PyLean.Bytecode.Uop

/-- Execute a single bytecode instruction step inside a `runLoop` goal by fetching
the concrete instruction from `P`, applying `runLoop_step` / `runLoop_step_ret`,
and simplifying using `PyLean.Bytecode.Lawful` and `execOp`. -/
syntax "py_step" : tactic
syntax "py_run" : tactic
syntax "py_run" num : tactic

macro_rules
  | `(tactic| py_step) => `(tactic| (
      first
      | (apply RomiPy.runLoop_step_ret;
         simp [PyLean.Bytecode.stepInstr, PyLean.Bytecode.beginInstr,
               PyLean.Bytecode.execOp, PyLean.Bytecode.afterInstr,
               PyLean.Bytecode.Uop.INTERPRETER_EXIT,
               PyLean.Bytecode.entryFrame, RomiPy.trampolineCode,
               PyLean.Bytecode.stk, PyLean.Bytecode.popN, PyLean.Bytecode.pushAll,
               PyLean.Bytecode.BM.lift, PyLean.Bytecode.RM.lift,
               liftM, monadLift, MonadLift.monadLift,
               PyLean.Bytecode.instrSize,
               RomiPy.mkCallFrame, bind, EStateM.bind, pure, EStateM.pure, *])
      | (apply RomiPy.runLoop_step;
         simp [PyLean.Bytecode.stepInstr, PyLean.Bytecode.beginInstr,
               PyLean.Bytecode.execOp, PyLean.Bytecode.afterInstr,
               PyLean.Bytecode.Uop.RESUME, PyLean.Bytecode.Uop.NOP,
               PyLean.Bytecode.Uop.NOT_TAKEN,
               PyLean.Bytecode.Uop.RETURN_VALUE, PyLean.Bytecode.Uop.popToPrevious,
               PyLean.Bytecode.Uop.loadIp, PyLean.Bytecode.Uop.frameClearAndPop,
               PyLean.Bytecode.Uop.leaveRecursivePy, PyLean.Bytecode.Uop.getFrame,
               PyLean.Bytecode.Uop._LOAD_BYTECODE, PyLean.Bytecode.Uop._MAYBE_INSTRUMENT,
               PyLean.Bytecode.Uop._QUICKEN_RESUME,
               PyLean.Bytecode.Uop._CHECK_PERIODIC_IF_NOT_YIELD_FROM,
               PyLean.Bytecode.Uop._CHECK_PERIODIC, PyLean.Bytecode.Uop.checkPeriodics,
               PyLean.Bytecode.Uop.LOAD_FAST, PyLean.Bytecode.Uop.LOAD_FAST_BORROW,
               PyLean.Bytecode.Uop.LOAD_FAST_CHECK, PyLean.Bytecode.Uop.LOAD_FAST_LOAD_FAST,
               PyLean.Bytecode.Uop.LOAD_FAST_BORROW_LOAD_FAST_BORROW,
               PyLean.Bytecode.Uop.STORE_FAST, PyLean.Bytecode.Uop.STORE_FAST_LOAD_FAST,
               PyLean.Bytecode.Uop.STORE_FAST_STORE_FAST,
               PyLean.Bytecode.Uop.LOAD_CONST, PyLean.Bytecode.Uop.LOAD_SMALL_INT,
               PyLean.Bytecode.Uop.LOAD_COMMON_CONSTANT,
               PyLean.Bytecode.Uop.POP_TOP, PyLean.Bytecode.Uop.PUSH_NULL,
               PyLean.Bytecode.Uop.COPY, PyLean.Bytecode.Uop.SWAP,
               PyLean.Bytecode.Uop.TO_BOOL, PyLean.Bytecode.Uop.UNARY_NOT,
               PyLean.Bytecode.Uop.UNARY_NEGATIVE, PyLean.Bytecode.Uop.UNARY_INVERT,
               PyLean.Bytecode.Uop.BINARY_OP, PyLean.Bytecode.Uop._SPECIALIZE_BINARY_OP,
               PyLean.Bytecode.Uop._BINARY_OP,
               PyLean.Bytecode.Uop.COMPARE_OP, PyLean.Bytecode.Uop._SPECIALIZE_COMPARE_OP,
               PyLean.Bytecode.Uop._COMPARE_OP,
               PyLean.Bytecode.Uop.IS_OP, PyLean.Bytecode.Uop.CONTAINS_OP,
               PyLean.Bytecode.Uop.POP_JUMP_IF_FALSE, PyLean.Bytecode.Uop.POP_JUMP_IF_TRUE,
               PyLean.Bytecode.Uop.POP_JUMP_IF_NONE, PyLean.Bytecode.Uop.POP_JUMP_IF_NOT_NONE,
               PyLean.Bytecode.Uop.JUMP_FORWARD, PyLean.Bytecode.Uop.JUMP_BACKWARD,
               PyLean.Bytecode.Uop.JUMP_BACKWARD_NO_INTERRUPT, PyLean.Bytecode.Uop.jumpBy,
               PyLean.Bytecode.Uop.BUILD_TUPLE, PyLean.Bytecode.Uop.UNPACK_SEQUENCE,
               PyLean.Bytecode.Uop.getLocal, PyLean.Bytecode.Uop.setLocal,
               PyLean.Bytecode.Uop.getConst, PyLean.Bytecode.Uop.getCode,
               PyLean.Bytecode.Uop.getName,
               PyLean.Bytecode.stk, PyLean.Bytecode.stkK,
               PyLean.Bytecode.popN, PyLean.Bytecode.peekN, PyLean.Bytecode.pushAll,
               PyLean.Bytecode.BM.lift, PyLean.Bytecode.RM.lift,
               liftM, monadLift, MonadLift.monadLift,
               PyLean.Bytecode.instrSize, PyLean.Bytecode.entryFrame,
               RomiPy.mkCallFrame, bind, EStateM.bind, pure, EStateM.pure, *])))
  | `(tactic| py_run) => `(tactic| repeat py_step)
  | `(tactic| py_run $n:num) => `(tactic| iterate $n py_step)

end RomiPy
