# ROMI Prover Playbook

Follow these four steps strictly for every target function you verify with ROMI.

## 1. Extract & Mirror
- Run `romi extract --pack <pack> <file>::<fn>` to inspect the exact source span, docstring, local helpers, and pre-existing Language Pack models (`recommended_imports`).
- Import **only** the specific leaf model modules needed (never the top-level `<Lang>Lean` barrel).
- Mirror the function body line-by-line in Lean under `lean/UserModels/`: same branch order, same check order, same error/exception types and messages, same integer/float semantics, and explicit line citations (`<file>:<start>-<end>`).
- Model loops with explicit `fuel : Nat`; fuel exhaustion is never a valid target-language outcome.

## 2. Differential Test (Before Proving)
- Write an edge-heavy case generator covering `0`, `±1`, every branch boundary, type min/max, empty collections, malformed inputs, and special floats.
- Run `romi diff` until **100% agreement on ≥50,000 cases across ≥3 seeds**.
- A mismatch between the model and the real runtime is a **model bug** until proven otherwise. Fix the model before stating properties.

## 3. State Properties & Finish Proofs (or Refute)
- Quantify every property over **all** valid inputs. Every hypothesis must be a documented precondition or a type invariant—never assume away overflow, bounds, or edge inputs.
- Never weaken a false property to get a proof:
  - **Proven:** finish a full Lean 4 proof `thm : prop` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Forbidden: `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `@[extern]`, `implemented_by`, custom axioms.
  - **Refuted:** prove `thm : ¬ prop`, create `bugs/<bug-id>.yaml` and a standalone runtime reproducer printing `REPRODUCED <bug-id>` as its final stdout line on the real runtime.
  - **Refute → Fix → Flip:** after fixing the bug in target code, update the Lean mirror to match the fixed code and flip the **exact same theorem** from `refuted` to `proven`.
- Run `romi audit` and confirm zero failures.

## 4. Independent Zero-Hollow Review
- Hand off to a **separate reviewing agent in a fresh context** running `REVIEW_PROMPT.md`.
- Only entries marked `FAITHFUL` in `review.tsv` count as verified by `romi verify`.
