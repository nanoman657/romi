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

---

## Language Pack Addendum (Julia 1.11 (JuliaLean))

# Julia Pitfalls (ROMI Prover & Reviewer Addendum)

Apply these checks alongside `REVIEW_PROMPT.md` whenever mirroring, proving, or reviewing Julia code against `JuliaLean`.

## 1. Fixed-Width Integer Wraparound
- Julia machine integers (`Int8`..`Int128`, `UInt8`..`UInt128`) wrap silently in two's complement arithmetic.
- **`-typemin(T) == typemin(T)`** for every signed integer type `T` (`-Int8(-128) == Int8(-128)`), and `abs(typemin(T)) == typemin(T)`. Never assume `-x > 0` for `x < 0` or `abs(x) >= 0`.
- Unsigned subtraction and negation wrap modulo `2^bits` (`-UInt8(1) == 0xff`).

## 2. 1-Based Indexing & Unchecked Access
- Arrays, tuples, and strings use 1-based indexing; `OffsetArrays` or custom `AbstractArray`s can have arbitrary indices (`firstindex`/`lastindex`/`eachindex`).
- `@inbounds`, `unsafe_load`, and `unsafe_store!` require proving indices are in bounds **derived from the function's real inputs**—never assume `1 <= i <= length(a)` as a hypothesis (the classic hollow-proof trap that invalidated 128/130 first-pass `julia-in-lean` proofs).

## 3. Abstract Types & Multiple Dispatch
- Do not prove claims about unconstrained `Number` or `AbstractArray`: either prove over concrete Base types (`Int8`..`UInt128`, `Float64`, `StepRange`, `String`) or pass user methods explicitly as theorem parameters with explicit algebraic hypotheses (e.g. `StrictWeak lt`).
- Check dispatch specificity and promotion rules; mixed-type operations (`Int8` + `UInt8`, `Union{T, Missing}`) frequently take separate methods.

## 4. Floating-Point & Ranges
- Never use Lean's opaque `Float`; model exact IEEE-754 bit patterns or exact rationals where appropriate.
- `LinRange` and `StepRangeLen` have distinct rounding semantics; check monotonicity, endpoint preservation, and `NaN`/`-0.0`/`Inf` behavior explicitly.

## 5. Reproducers & Anti-Hollow Gate
- Every refutation requires a standalone `.jl` script whose final stdout line is `REPRODUCED <id>` on real `julia`.
- Apply the broken-stub test: if `fun _ => .error .argumentError` or a constant function satisfies the theorem, mark `HOLLOW`.
