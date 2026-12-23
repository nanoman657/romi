#!/usr/bin/env python3
"""50,000-case multi-seed differential test for the Python showcase models vs. real PyPI packages."""

from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
from pathlib import Path

import packaging.version as pv
import urllib3.util.url as uurl
import werkzeug.datastructures as wds

ROOT = Path(__file__).resolve().parent
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "showcasediff"


def gen_werkzeug(rng: random.Random) -> dict:
    units = rng.choice(["bytes", "bytes", "bytes", "items", ""])
    n_ranges = rng.choice([0, 1, 1, 1, 1, 2])
    edges = [-1000, -500, -10, -1, 0, 1, 5, 10, 100, 500, 10**9]
    ranges = []
    for _ in range(n_ranges):
        if rng.random() < 0.5:
            # Suffix range (-k, None) or open-ended range (s >= 0, None)
            s = rng.choice(edges) if rng.random() < 0.7 else rng.randint(-200, 200)
            ranges.append([s, None])
        else:
            # Explicit interval: Range.__init__ requires 0 <= start < end (or valid start <= end)
            s = rng.choice([0, 1, 5, 10, 100, 500]) if rng.random() < 0.6 else rng.randint(0, 200)
            e = s + (rng.choice([1, 2, 10, 100, 500]) if rng.random() < 0.6 else rng.randint(1, 200))
            ranges.append([s, e])
    length = None if rng.random() < 0.1 else (rng.choice([-5, 0, 1, 10, 100, 500]) if rng.random() < 0.7 else rng.randint(-10, 300))
    return {"mod": "werkzeug", "fn": "range_for_length", "units": units, "ranges": ranges, "length": length}


def gen_urllib3(rng: random.Random) -> dict:
    toks = ["", ".", "..", "a", "b", "c", "foo", "..a", "a."]
    n = rng.randint(0, 7)
    segs = [rng.choice(toks) for _ in range(n)]
    path = "/".join(segs)
    return {"mod": "urllib3", "fn": "_remove_path_dot_segments", "path": path}


def gen_packaging(rng: random.Random) -> dict:
    epoch = rng.choice([0, 0, 1, 2, 10])
    rel_len = rng.randint(1, 5)
    release = [rng.choice([0, 0, 1, 2, 10, 99]) for _ in range(rel_len)]
    pre = None if rng.random() < 0.5 else [rng.choice(["a", "b", "rc"]), rng.choice([0, 1, 2, 15])]
    post = None if rng.random() < 0.6 else rng.choice([0, 1, 5])
    dev = None if rng.random() < 0.6 else rng.choice([0, 1, 9])
    if rng.random() < 0.6:
        loc = None
    else:
        loc = [rng.choice([0, 1, 42, "ubuntu", "alpha", "g1a2b"]) for _ in range(rng.randint(1, 3))]
    return {
        "mod": "packaging",
        "fn": "_cmpkey",
        "epoch": epoch,
        "release": release,
        "pre": pre,
        "post": post,
        "dev": dev,
        "local": loc,
    }


def run_python(case: dict) -> dict:
    mod = case["mod"]
    if mod == "werkzeug":
        r = wds.Range(case["units"], [tuple(p) for p in case["ranges"]])
        res = r.range_for_length(case["length"])
        return {"ok": list(res) if res is not None else None}
    if mod == "urllib3":
        return {"ok": uurl._remove_path_dot_segments(case["path"])}
    if mod == "packaging":
        pre = tuple(case["pre"]) if case["pre"] is not None else None
        post = ("post", case["post"]) if case["post"] is not None else None
        dev = ("dev", case["dev"]) if case["dev"] is not None else None
        loc = tuple(case["local"]) if case["local"] is not None else None
        key = pv._cmpkey(case["epoch"], tuple(case["release"]), pre, post, dev, loc)
        out = [key[0], list(key[1]), list(key[2])]
        if len(key) == 4:
            out.append([[seg[0], seg[1]] for seg in key[3]])
        return {"ok": out}
    raise ValueError(mod)


def run_seed(seed: int, total: int) -> bool:
    rng = random.Random(seed)
    gens = [gen_werkzeug, gen_urllib3, gen_packaging]
    cases = [gens[i % len(gens)](rng) for i in range(total)]

    payload = "".join(json.dumps(c, separators=(",", ":")) + "\n" for c in cases)
    proc = subprocess.run([str(LEAN_BIN)], input=payload, capture_output=True, text=True, check=True)
    lean_out = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(lean_out) == len(cases)

    mismatches = 0
    by_mod: dict[str, list[int]] = {}
    for c, lo in zip(cases, lean_out):
        po = run_python(c)
        cnt = by_mod.setdefault(c["mod"], [0, 0])
        cnt[0] += 1
        if po == lo:
            cnt[1] += 1
        else:
            mismatches += 1
            if mismatches <= 10:
                print(f"MISMATCH seed={seed} case={c}\n  py={po}\n  lean={lo}", file=sys.stderr)
    summary = ", ".join(f"{m}={g}/{n}" for m, (n, g) in sorted(by_mod.items()))
    print(f"seed={seed}: {total - mismatches}/{total} agree ({summary})")
    return mismatches == 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=50000)
    ap.add_argument("--seeds", default="0,1,2")
    args = ap.parse_args()
    seeds = [int(s) for s in args.seeds.split(",") if s.strip()]
    ok = True
    for s in seeds:
        if not run_seed(s, args.cases):
            ok = False
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
