import Lean

/-!
Language-agnostic ROMI property registry.

Every formal property about target source code gets one `Entry`. `Romi.Audit`
verifies that each `proven` entry provides `thm : prop`, each `refuted` entry
provides `thm : ¬ prop` plus a runtime reproducer `bug` id, and every settled
theorem depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Romi.Registry

inductive Status where
  /-- The property holds for all quantified inputs; `thm : prop`. -/
  | proven
  /-- A counterexample exists; `thm : ¬ prop`, backed by a real runtime reproducer. -/
  | refuted
  /-- Stated but neither proven nor refuted yet; does not count towards verified coverage. -/
  | open
  deriving Repr, DecidableEq, Inhabited

structure Entry where
  id : String
  /-- Target source file path (relative to repo root). -/
  sourceFile : String
  /-- Target functions/methods covered by this property. -/
  targetFns : List String
  /-- Plain-English statement quantified over all valid inputs. -/
  statement : String
  /-- Origin of the contract: docstring, docs, RFC, or "invariant". -/
  source : String
  status : Status
  prop : Lean.Name
  thm : Option Lean.Name := none
  /-- Required for `refuted` entries: bug/reproducer id under `bugs/`. -/
  bug : Option String := none
  /-- Optional (required in zero-test mode): theorem proving bytecode refinement via `evalFunc`/`evalFrame`. -/
  refinement : Option Lean.Name := none
  notes : String := ""
  deriving Inhabited

end Romi.Registry
