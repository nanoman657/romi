#!/usr/bin/env python3
"""Extract a Julia function definition and resolve Base calls against packs/julia/romi-index.json.

Usage:
  python3 packs/julia/adapters/extract.py path/to/file.jl::fn_name [--index ...] [--human]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

PACK_ROOT = Path(__file__).resolve().parent.parent

FUNC_DEF_RE = re.compile(r"^\s*function\s+([A-Za-z_][A-Za-z0-9_!.]*)\s*\(([^)]*)\)")
ONELINE_DEF_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_!.]*)\s*\(([^)]*)\)\s*=(?!=)")
BLOCK_OPEN_RE = re.compile(r"^\s*(?:function|if|for|while|let|begin|try|struct|mutable\s+struct|module|quote|do)\b")
BLOCK_END_RE = re.compile(r"^\s*end\b")
CALL_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_!.]*)\s*\(")


def extract_julia_fn(file_path: Path, fn_name: str, index_path: Path) -> dict:
    if not file_path.is_file():
        raise FileNotFoundError(f"Julia source file not found: {file_path}")
    lines = file_path.read_text(encoding="utf-8").splitlines()

    start_idx = None
    end_idx = None
    sig = ""

    for i, line in enumerate(lines):
        m = FUNC_DEF_RE.match(line)
        if m and (m.group(1) == fn_name or m.group(1).split(".")[-1] == fn_name):
            start_idx = i
            sig = line.strip()
            depth = 1
            for j in range(i + 1, len(lines)):
                ln = lines[j].split("#", 1)[0]
                if BLOCK_OPEN_RE.match(ln):
                    depth += 1
                if BLOCK_END_RE.match(ln):
                    depth -= 1
                    if depth == 0:
                        end_idx = j
                        break
            if end_idx is None:
                end_idx = len(lines) - 1
            break
        m2 = ONELINE_DEF_RE.match(line)
        if m2 and (m2.group(1) == fn_name or m2.group(1).split(".")[-1] == fn_name):
            start_idx = i
            end_idx = i
            sig = line.strip()
            break

    if start_idx is None or end_idx is None:
        raise LookupError(f"Julia function {fn_name!r} not found in {file_path}")

    # Check for triple-quoted docstring immediately above function.
    docstring = None
    if start_idx > 0 and lines[start_idx - 1].strip() == '"""':
        for k in range(start_idx - 2, -1, -1):
            if lines[k].strip() == '"""':
                docstring = "\n".join(lines[k + 1:start_idx - 1]).strip()
                break

    snippet = "\n".join(lines[start_idx:end_idx + 1])
    index = json.loads(index_path.read_text(encoding="utf-8"))
    symbols = index["symbols"]

    matched: dict[str, dict] = {}
    recommended: set[str] = set()
    req_areas: set[str] = {"Core"}
    known_bugs: list[dict] = []

    calls = set(CALL_RE.findall(snippet))
    if ":" in snippet and ("StepRange" in snippet or "reverse" in calls or "length" in calls):
        calls.add("StepRange")
    for c in sorted(calls):
        for cand in (c, f"Base.{c}", f"Base.Checked.{c}"):
            if cand in symbols:
                info = symbols[cand]
                matched[c] = {"symbol": cand, **info}
                recommended.add(info["lean_module"])
                req_areas.update(info["required_areas"])
                for bid in info.get("known_bugs", ()):
                    known_bugs.append({"bug_id": bid, "symbol": cand, "ref": c})
                break

    return {
        "target": f"{file_path}::{fn_name}",
        "file": str(file_path),
        "qualname": fn_name,
        "start_line": start_idx + 1,
        "end_line": end_idx + 1,
        "signature": sig,
        "docstring": docstring,
        "source": snippet,
        "stdlib_matches": matched,
        "recommended_imports": sorted(recommended),
        "required_areas": sorted(req_areas),
        "known_bugs": known_bugs,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Extract Julia function and resolve JuliaLean dependencies")
    ap.add_argument("target", help="<path/to/file.jl>::<fn>")
    ap.add_argument("--index", type=Path, default=PACK_ROOT / "romi-index.json")
    ap.add_argument("--human", action="store_true")
    args = ap.parse_args()

    try:
        file_part, fn_name = args.target.split("::", 1)
        data = extract_julia_fn(Path(file_part), fn_name, args.index)
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)

    if args.human:
        print(f"Target: {data['target']} (lines {data['start_line']}-{data['end_line']})")
        print(f"Signature: {data['signature']}")
        print(f"Required areas: {', '.join(data['required_areas'])}")
        print(f"Recommended imports: {', '.join(data['recommended_imports'])}")
    else:
        print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
