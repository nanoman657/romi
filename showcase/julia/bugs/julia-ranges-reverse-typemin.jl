#!/usr/bin/env julia
# Reproducer for julia-ranges-reverse-typemin (Julia 1.11.9 base/range.jl:1382)
r = Int8(0):typemin(Int8):typemin(Int8)
@assert length(r) == 2
@assert length(reverse(r)) == 0
@assert last(reverse(r)) == Int8(-127)
println("REPRODUCED julia-ranges-reverse-typemin")
