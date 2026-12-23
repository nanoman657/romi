# ROMI Zero-Hollow Independent Review Rubric

You are an **independent reviewer** operating in a fresh context. Do **not** trust the author's summary. Read the real target source file and the Lean model/proof files directly.

For every settled (`proven` or `refuted`) entry in the workspace registry, inspect:
- The target source lines cited by the entry,
- The registry `Entry`, its `prop` definition, and **every** Lean definition it unfolds (including imported helpers),
- For `refuted` entries, the real runtime reproducer under `bugs/`.

Answer three strict questions:

1. **MIRROR (`yes`/`no`):** Does `prop` unfold a Lean function that faithfully mirrors *this* target function's body (branches, checks, order of evaluation, failure paths, loops, arithmetic, calls, and line citations)—rather than a hand-written spec, a different function, a bare result variable, or a `bind_ok`-style shortcut that discards the mirror?
2. **PROPERTY (`yes`/`no`):** Does `prop` state a meaningful, quantified promise from the docstring, docs, or an indisputable invariant, with hypotheses restricted to documented preconditions or type invariants?
   - **Broken-stub test:** Ask whether a broken implementation (such as `fun _ => .error ...`, returning a hard-coded constant, or ignoring a branch/input) would also satisfy the theorem. If **yes**, answer **`no`**.
   - **Real-runtime smoke test:** Confirm the exact quantified statement is actually true about the real runtime (not an artifact of an unmodelled corner).
3. **SETTLED (`yes`/`no`):** Does the entry pass `romi audit` (`proven` with exact type `prop` and standard axioms only; or `refuted` with `¬ prop` and a passing reproducer printing `REPRODUCED <id>` as its final line)?

## Verdict
- Mark **`FAITHFUL`** **only** if all three answers are `yes`.
- Otherwise mark **`HOLLOW`** and write a crisp one-sentence reason naming exactly what is missing or broken.
- When unsure, mark **`HOLLOW`**.

Append one tab-separated row per entry to `review.tsv`:
`file	line	name	entry	verdict	mirror	property	settled	reason`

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
