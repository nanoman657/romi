import Romi.Registry
import UserModels.JuliaRangeReverse

namespace UserModels

open Romi.Registry

def entries : List Entry := [
  { id := "julia-ranges-reverse-typemin"
    sourceFile := "base/range.jl"
    targetFns := ["Base._reverse", "Base.StepRange"]
    statement := "Reversing any successfully constructed StepRange{Int8, Int8} preserves its element count."
    source := "Base.reverse docstring (Julia 1.11.9 base/range.jl:1382 & 334-384)"
    status := .refuted
    prop := ``JuliaRangeReverse.JuliaReversePreservesCount
    thm := some ``JuliaRangeReverse.juliaReversePreservesCount_refuted
    bug := some "julia-ranges-reverse-typemin"
    notes := "Int8(0):Int8(-128):Int8(-128) has length 2, but reverse wraps -Int8(-128) back to -128 and yields -128:-128:-127 (length 0)." },
  { id := "julia-ranges-reverse-exact-spec"
    sourceFile := "base/range.jl"
    targetFns := ["Base._reverse (patched)"]
    statement := "With non-wrapping widened step negation, reversing any StepRange swaps start=stop, negates step, preserves exact element count, and sets stop=start when non-empty."
    source := "Base.reverse docstring (Refute -> Fix -> Proven flip)"
    status := .proven
    prop := ``JuliaRangeReverse.JuliaReverseExactSpec
    thm := some ``JuliaRangeReverse.juliaReverseExactSpec_proven }
]

end UserModels
