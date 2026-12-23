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
