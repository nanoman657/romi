#!/usr/bin/env python3
"""50,000-case multi-seed differential test for JuliaLean StepRange/reverse vs. real Julia 1.11."""

from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "showcasediff"

JULIA_DRIVER = """\
for line in eachline(stdin)
    s = strip(line)
    isempty(s) && continue
    parts = split(s, ",")
    a = Int8(parse(Int, parts[1]))
    st = Int8(parse(Int, parts[2]))
    b = Int8(parse(Int, parts[3]))
    try
        r = a:st:b
        r2 = reverse(r)
        println("OK,", Int(first(r)), ",", Int(step(r)), ",", Int(last(r)), ",", length(r),
                ",", Int(first(r2)), ",", Int(step(r2)), ",", Int(last(r2)), ",", length(r2))
    catch e
        println("ERR,", nameof(typeof(e)))
    end
end
"""


def find_julia() -> str:
    j = shutil.which("julia")
    if j:
        return j
    cand = Path.home() / ".juliaup" / "bin" / "julia"
    if cand.is_file():
        return str(cand)
    raise FileNotFoundError("julia not found")


def run_seed(seed: int, total: int, julia_bin: str) -> bool:
    rng = random.Random(seed)
    edges = [-128, -127, -64, -2, -1, 0, 1, 2, 64, 126, 127]
    cases = []
    for _ in range(total):
        a = rng.choice(edges) if rng.random() < 0.5 else rng.randint(-128, 127)
        st = rng.choice(edges) if rng.random() < 0.5 else rng.randint(-128, 127)
        b = rng.choice(edges) if rng.random() < 0.5 else rng.randint(-128, 127)
        cases.append({"mod": "range", "fn": "reverse_i8_len", "a": a, "st": st, "b": b})

    lean_in = "".join(json.dumps(c, separators=(",", ":")) + "\n" for c in cases)
    lproc = subprocess.run([str(LEAN_BIN)], input=lean_in, capture_output=True, text=True, check=True)
    lean_out = [json.loads(ln) for ln in lproc.stdout.splitlines() if ln.strip()]
    assert len(lean_out) == len(cases)

    jl_in = "".join(f"{c['a']},{c['st']},{c['b']}\n" for c in cases)
    jproc = subprocess.run([julia_bin, "-e", JULIA_DRIVER], input=jl_in, capture_output=True, text=True, check=True)
    jl_lines = [ln.strip() for ln in jproc.stdout.splitlines() if ln.strip()]
    assert len(jl_lines) == len(cases)

    mismatches = 0
    for c, lo, jl in zip(cases, lean_out, jl_lines):
        if jl.startswith("OK,"):
            nums = [int(x) for x in jl.split(",")[1:]]
            jo = {"ok": nums}
        else:
            _, cls = jl.split(",", 1)
            jo = {"exc": cls}
        agree = (lo == jo) if "ok" in jo else (lo.get("exc") == jo["exc"])
        if not agree:
            mismatches += 1
            if mismatches <= 10:
                print(f"MISMATCH seed={seed} case={c}\n  julia={jo}\n  lean={lo}", file=sys.stderr)
    print(f"seed={seed}: {total - mismatches}/{total} agree (julia 1.11 full 8-field vs JuliaLean)")
    return mismatches == 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=50000)
    ap.add_argument("--seeds", default="0,1,2")
    args = ap.parse_args()
    julia_bin = find_julia()
    ok = True
    for s in [int(x) for x in args.seeds.split(",") if x.strip()]:
        if not run_seed(s, args.cases, julia_bin):
            ok = False
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
