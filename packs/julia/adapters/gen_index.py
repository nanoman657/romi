#!/usr/bin/env python3
"""Generate romi-index.json for the JuliaLean ROMI Language Pack."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

PACK_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = PACK_ROOT / "lean"
JULIALEAN_DIR = LEAN_DIR / "JuliaLean"


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate romi-index.json for JuliaLean")
    ap.add_argument("--out", type=Path, default=PACK_ROOT / "romi-index.json")
    ap.add_argument("--upstream", type=Path, default=None, help="Optional path to julia-in-lean/julia-base")
    args = ap.parse_args()

    toolchain = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    areas = {
        "Core": {
            "module_count": 1,
            "model_modules": ["JuliaLean.Core"],
            "deps": [],
            "has_difftest": True,
        },
        "Range": {
            "module_count": 1,
            "model_modules": ["JuliaLean.Range.Model"],
            "deps": ["Core"],
            "has_difftest": True,
        },
    }

    symbols = {
        "Base.negate": {
            "source_file": "base/int.jl",
            "lines": [84, 86],
            "area": "Core",
            "lean_module": "JuliaLean.Core",
            "lean_defs": ["jlNeg", "wrapInt"],
            "lemma_modules": [],
            "required_areas": ["Core"],
            "import_hygiene": "clean",
            "review_status": "FAITHFUL",
            "diff_verified": True,
            "known_bugs": [],
        },
        "Base.Checked.checked_neg": {
            "source_file": "base/checked.jl",
            "lines": [96, 102],
            "area": "Core",
            "lean_module": "JuliaLean.Core",
            "lean_defs": ["checkedNeg"],
            "lemma_modules": [],
            "required_areas": ["Core"],
            "import_hygiene": "clean",
            "review_status": "FAITHFUL",
            "diff_verified": True,
            "known_bugs": [],
        },
        "Base.StepRange": {
            "source_file": "base/range.jl",
            "lines": [334, 384],
            "area": "Range",
            "lean_module": "JuliaLean.Range.Model",
            "lean_defs": ["StepRng", "mkStepRange", "stepRangeLast", "trueCount"],
            "lemma_modules": [],
            "required_areas": ["Core", "Range"],
            "import_hygiene": "clean",
            "review_status": "FAITHFUL",
            "diff_verified": True,
            "known_bugs": [],
        },
        "Base.reverse": {
            "source_file": "base/range.jl",
            "lines": [1382, 1382],
            "area": "Range",
            "lean_module": "JuliaLean.Range.Model",
            "lean_defs": ["reverseWrapping", "reverseExact"],
            "lemma_modules": [],
            "required_areas": ["Core", "Range"],
            "import_hygiene": "clean",
            "review_status": "FAITHFUL",
            "diff_verified": True,
            "known_bugs": ["julia-ranges-reverse-typemin"],
        },
    }

    # Optionally merge upstream MilesCranmer/julia-in-lean registry entries if supplied.
    if args.upstream and (args.upstream / "registry.tsv").is_file():
        for line in (args.upstream / "registry.tsv").read_text(encoding="utf-8").splitlines()[1:]:
            parts = line.split("\t")
            if len(parts) < 4:
                continue
            eid, status, src, fn = parts[0], parts[1], parts[2], parts[3]
            if status not in ("proven", "refuted"):
                continue
            key = f"Base.{fn}"
            if key not in symbols and re.match(r"^[A-Za-z0-9_!.]+$", fn):
                symbols[key] = {
                    "source_file": src,
                    "lines": [1, 1],
                    "area": "Core",
                    "lean_module": "JuliaLean.Core",
                    "lean_defs": [],
                    "lemma_modules": [],
                    "required_areas": ["Core"],
                    "import_hygiene": "clean",
                    "review_status": "UNREVIEWED",
                    "diff_verified": False,
                    "known_bugs": [eid] if status == "refuted" else [],
                }

    index = {
        "schema_version": 1,
        "pack_id": "julia",
        "runtime_version": "1.11.9",
        "upstream_commit": "de862b5",
        "pack_commit": "local",
        "lean_toolchain": toolchain,
        "stats": {
            "total_indexed_symbols": len(symbols),
            "faithful_symbols": sum(1 for v in symbols.values() if v["review_status"] == "FAITHFUL"),
            "areas_count": len(areas),
            "bad_barrel_imports": [],
        },
        "areas": areas,
        "symbols": dict(sorted(symbols.items())),
    }
    args.out.write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.out}: {len(symbols)} symbols across {len(areas)} areas")


if __name__ == "__main__":
    main()
