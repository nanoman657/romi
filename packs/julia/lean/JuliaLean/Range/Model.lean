import JuliaLean.Core

/-!
Leaf model of Julia 1.11.9 `Base.StepRange` construction (`base/range.jl:334-384`)
and `Base._reverse(::OrdinalRange, ::Colon)` (`base/range.jl:1382`) for fixed-width
signed integer types (`Int8`..`Int64`).
-/

namespace JuliaLean.Range

open JuliaLean

structure StepRng where
  ty : IntTy
  start : Int
  step : Int
  stop : Int
  deriving Repr, DecidableEq, Inhabited

/-- Exact mathematical element count of an arithmetic progression `(a, st, b)` with `st ≠ 0`. -/
def trueCount (a st b : Int) : Nat :=
  if st > 0 then
    if b < a then 0 else ((b - a) / st).toNat + 1
  else if st < 0 then
    if b > a then 0 else ((a - b) / (-st)).toNat + 1
  else 0

/-- Exact last element reached by `(a, st, b)` mirroring Julia 1.11.9 `steprange_last`
(`base/range.jl:334-368`) and `steprange_last_empty` (`base/range.jl:369-378`:
`start - oneunit(start)` for `step > 0`, `start + oneunit(start)` for `step < 0`). -/
def stepRangeLast (a st b : Int) : Int :=
  if st > 0 then
    if b < a then a - 1 else a + ((b - a) / st) * st
  else if st < 0 then
    if b > a then a + 1 else a - ((a - b) / (-st)) * (-st)
  else a

/-- Mirror of Julia 1.11.9 `StepRange{T, T}(a, st, b)` (`base/range.jl:384`): rejects `st == 0`. -/
def mkStepRange (t : IntTy) (a st b : Int) : Jl StepRng :=
  if st == 0 then
    .error (.argumentError "step cannot be zero")
  else
    .ok ⟨t, a, st, stepRangeLast a st b⟩

/-- Mirror of Julia 1.11.9 `_reverse(r::OrdinalRange, ::Colon)` (`base/range.jl:1382`):
    rebuilds with wrapping `jlNeg r.ty r.step` (`negate(step(r))`). -/
def reverseWrapping (r : StepRng) : Jl StepRng :=
  let nst := jlNeg r.ty r.step
  mkStepRange r.ty r.stop nst r.start

/-- Patched `_reverse` using a widened signed step (`StepRange{T, S}` with exact `-r.step`
in Lean `Int`, avoiding two's-complement wraparound on `typemin(T)`). -/
def reverseExact (r : StepRng) : Jl StepRng :=
  if r.step == 0 then
    .error (.argumentError "step cannot be zero")
  else
    .ok ⟨r.ty, r.stop, -r.step, stepRangeLast r.stop (-r.step) r.start⟩

end JuliaLean.Range
