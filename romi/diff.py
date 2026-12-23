"""Language-agnostic JSON-lines differential testing engine (`romi diff`)."""

from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass
class DiffReport:
    total: int
    agreed: int
    mismatches: list[dict[str, Any]]
    by_fn: dict[str, list[int]]

    @property
    def ok(self) -> bool:
        return self.agreed == self.total and self.total > 0


def results_agree(runtime_res: dict[str, Any], lean_res: dict[str, Any]) -> bool:
    if "internal_error" in runtime_res or "internal_error" in lean_res:
        return False
    if "ok" in runtime_res or "ok" in lean_res:
        return runtime_res == lean_res
    if runtime_res.get("exc") != lean_res.get("exc"):
        return False
    lmsg = str(lean_res.get("msg", ""))
    rmsg = str(runtime_res.get("msg", ""))
    return lmsg.startswith("~") or rmsg == lmsg


def run_jsonl_process(cmd: list[str], cases: list[dict[str, Any]], cwd: Path | None = None) -> list[dict[str, Any]]:
    payload = "".join(json.dumps(c, separators=(",", ":")) + "\n" for c in cases)
    proc = subprocess.run(cmd, input=payload, cwd=cwd, capture_output=True, text=True, check=True)
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(cases):
        raise RuntimeError(
            f"process {' '.join(cmd)} returned {len(lines)} lines for {len(cases)} cases; stderr={proc.stderr!r}"
        )
    return [json.loads(ln) for ln in lines]


def run_differential_test(
    lean_cmd: list[str],
    runtime_cmd: list[str],
    lean_cases: list[dict[str, Any]],
    runtime_cases: list[dict[str, Any]] | None = None,
    cwd: Path | None = None,
    max_mismatches: int = 20,
) -> DiffReport:
    """Compare Lean model outputs against real runtime outputs over JSONL."""
    rt_cases = runtime_cases if runtime_cases is not None else lean_cases
    if len(rt_cases) != len(lean_cases):
        raise ValueError("lean_cases and runtime_cases must have the same length")

    lean_out = run_jsonl_process(lean_cmd, lean_cases, cwd=cwd)
    rt_out = run_jsonl_process(runtime_cmd, rt_cases, cwd=cwd)

    mismatches: list[dict[str, Any]] = []
    by_fn: dict[str, list[int]] = {}
    agreed = 0

    for idx, (lc, rc, lo, ro) in enumerate(zip(lean_cases, rt_cases, lean_out, rt_out)):
        fn = str(lc.get("fn", rc.get("fn", "<fn>")))
        counts = by_fn.setdefault(fn, [0, 0])
        counts[0] += 1
        if results_agree(ro, lo):
            agreed += 1
            counts[1] += 1
        elif len(mismatches) < max_mismatches:
            mismatches.append(
                {"index": idx, "case": lc, "runtime": ro, "lean": lo}
            )

    return DiffReport(total=len(lean_cases), agreed=agreed, mismatches=mismatches, by_fn=by_fn)
