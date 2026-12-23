#!/usr/bin/env python3
"""Deterministic bridge auditor/metadata generator for RomiPy's 29 PyLean areas."""

from __future__ import annotations

import json
import sys
from pathlib import Path

DEFAULT_PYLEAN = Path(__file__).resolve().parent.parent.parent / "python-formalization"

EXPECTED_AREAS = [
    "Accel",
    "AsyncioFut",
    "AsyncioLocks",
    "Binary64",
    "Bytecode",
    "BytesObj",
    "CoreLibs",
    "Datetime",
    "Decimal",
    "DictSet",
    "Fractions",
    "ImportSys",
    "Ipaddress",
    "Itertools",
    "JsonMod",
    "ListSort",
    "LongObj",
    "MathInt",
    "Pickle",
    "PyGrammar",
    "PyIO",
    "RangeSlice",
    "Sequences",
    "StrSearch",
    "TextLibs",
    "ThreadingPrims",
    "TypeObj",
    "UnicodeObj",
]


def audit_areas(pylean_root: Path = DEFAULT_PYLEAN) -> dict:
    idx_path = pylean_root / "romi-index.json"
    idx = json.loads(idx_path.read_text(encoding="utf-8"))
    areas = sorted(idx.get("areas", {}).keys()) if isinstance(idx.get("areas"), dict) else sorted(set(idx.get("areas", [])))
    lean_dirs = sorted(p.name for p in (pylean_root / "lean" / "PyLean").iterdir() if p.is_dir())
    missing = sorted(set(lean_dirs) - set(EXPECTED_AREAS))
    return {
        "index_areas": len(areas),
        "lean_area_dirs": lean_dirs,
        "count": len(lean_dirs),
        "missing_from_bridge": missing,
    }


def main() -> int:
    info = audit_areas()
    print(json.dumps(info, indent=2))
    if info["missing_from_bridge"]:
        print(f"MISSING AREAS: {info['missing_from_bridge']}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
