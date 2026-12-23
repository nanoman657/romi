"""End-to-end verification gate (`romi verify`): audit + reproducers + zero-hollow review + certificates."""

from __future__ import annotations

import csv
import json
import re
import subprocess
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from romi.audit import run_lean_audit
from romi.pack import LanguagePack, load_pack


@dataclass
class EntryStatus:
    id: str
    status: str  # proven | refuted | open
    source_file: str
    target_fns: list[str]
    statement: str
    bug: str | None = None
    refinement: str | None = None
    review_verdict: str = "UNREVIEWED"
    review_reason: str = ""
    repro_passed: bool | None = None
    repro_detail: str = ""


@dataclass
class VerificationResult:
    ok: bool
    pack_id: str
    runtime_version: str
    audit_ok: bool
    audit_output: str
    zero_test: bool = False
    entries: list[EntryStatus] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)


def _iter_brace_blocks(text: str) -> list[str]:
    """Yield `{ ... }` blocks while respecting double-quoted strings and Lean comments."""
    blocks: list[str] = []
    n = len(text)
    i = 0
    in_line_comment = False
    block_comment_depth = 0
    in_string = False
    brace_stack: list[int] = []

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
            i += 1
            continue

        if block_comment_depth > 0:
            if ch == "/" and nxt == "-":
                block_comment_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_comment_depth -= 1
                i += 2
            else:
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_comment_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue

        if ch == "{":
            brace_stack.append(i)
        elif ch == "}" and brace_stack:
            start = brace_stack.pop()
            if not brace_stack:
                blocks.append(text[start : i + 1])
        i += 1

    return blocks


def parse_workspace_registry(lean_dir: Path) -> list[EntryStatus]:
    """Parse `Romi.Registry.Entry` definitions from Registry.lean / Entries.lean inside a .romi workspace."""
    entries: list[EntryStatus] = []
    id_re = re.compile(r'\bid\s*:=\s*"([^"]+)"')
    for path in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in path.parts or path.name == "Audit.lean":
            continue
        text = path.read_text(encoding="utf-8")
        for block in _iter_brace_blocks(text):
            idm = id_re.search(block)
            if not idm:
                continue
            eid = idm.group(1)
            sm = re.search(r"\bstatus\s*:=\s*\.?(proven|refuted|open)\b", block)
            if not sm:
                continue
            status = sm.group(1)
            fm = re.search(r'\b(?:sourceFile|pyFile)\s*:=\s*"([^"]*)"', block)
            stm = re.search(r'\bstatement\s*:=\s*"([^"]*)"', block)
            bm = re.search(r'\bbug\s*:=\s*some\s*"([^"]+)"', block)
            rm = re.search(r"\brefinement\s*:=\s*some\s*`+([A-Za-z0-9_.']+)", block)
            fns_m = re.search(r"\b(?:targetFns|pyFns)\s*:=\s*\[([^\]]*)\]", block)
            fns = re.findall(r'"([^"]+)"', fns_m.group(1)) if fns_m else []
            entries.append(
                EntryStatus(
                    id=eid,
                    status=status,
                    source_file=fm.group(1) if fm else "",
                    target_fns=fns,
                    statement=stm.group(1) if stm else "",
                    bug=bm.group(1) if bm else None,
                    refinement=rm.group(1) if rm else None,
                )
            )
    return entries


def load_reviews(review_path: Path) -> dict[tuple[str, str], tuple[str, str]]:
    """Map (source_file, fn_or_entry) -> (verdict, reason)."""
    out: dict[tuple[str, str], tuple[str, str]] = {}
    if not review_path.is_file():
        return out
    with review_path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE, escapechar="\\")
        for row in reader:
            verdict = row.get("verdict", "").strip()
            reason = row.get("reason", "").strip()
            src = row.get("file", "").strip()
            name = row.get("name", "").strip()
            if src and name:
                out[(src, name)] = (verdict, reason)
            eid = row.get("entry", "").strip()
            if eid:
                out[("__entry__", eid)] = (verdict, reason)
    return out


def find_repro_script(bugs_dir: Path, bug_id: str, extensions: list[str]) -> Path | None:
    for ext in extensions:
        cand = bugs_dir / f"{bug_id}{ext}"
        if cand.is_file():
            return cand
    yaml_path = bugs_dir / f"{bug_id}.yaml"
    if yaml_path.is_file():
        text = yaml_path.read_text(encoding="utf-8")
        m = re.search(r"^reproducer_script:\s*(.+)$", text, re.M)
        if m:
            p = (bugs_dir / m.group(1).strip().strip('"').strip("'")).resolve()
            if p.is_file():
                return p
    return None


def run_reproducer(pack: LanguagePack, script: Path, bug_id: str) -> tuple[bool, str]:
    cmd = pack.repro_cmd(script)
    proc = subprocess.run(cmd, cwd=script.parent, capture_output=True, text=True)
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    expected = f"REPRODUCED {bug_id}"
    if proc.returncode == 0 and lines and lines[-1] == expected:
        return True, expected
    return False, f"exit={proc.returncode}, last_line={lines[-1] if lines else '<empty>'!r}, stderr={proc.stderr.strip()!r}"


def verify_workspace(workspace_dir: Path, require_faithful: bool = True) -> VerificationResult:
    cfg_path = workspace_dir / "romi.toml"
    if not cfg_path.is_file():
        raise FileNotFoundError(f"romi.toml not found in {workspace_dir}; run `romi init` first")
    cfg = tomllib.loads(cfg_path.read_text(encoding="utf-8"))
    pack = load_pack(cfg["pack"]["path"])
    mode = str(cfg.get("mode", cfg.get("pack", {}).get("mode", "standard")))
    require_refinement = bool(cfg.get("require_refinement", False)) or mode == "zero-test"

    lean_dir = workspace_dir / "lean"
    bugs_dir = workspace_dir / "bugs"
    review_path = workspace_dir / "review.tsv"

    audit_ok, audit_output = run_lean_audit(lean_dir)
    entries = parse_workspace_registry(lean_dir)
    reviews = load_reviews(review_path)
    exts = list(pack.manifest["pack"]["language_extensions"])

    errors: list[str] = []
    if not audit_ok:
        errors.append("Lean zero-escape audit failed")

    for e in entries:
        # Match review by entry id first, then by (source_file, fn).
        if ("__entry__", e.id) in reviews:
            e.review_verdict, e.review_reason = reviews[("__entry__", e.id)]
        else:
            for fn in e.target_fns:
                if (e.source_file, fn) in reviews:
                    e.review_verdict, e.review_reason = reviews[(e.source_file, fn)]
                    break

        if require_refinement and e.status in ("proven", "refuted") and not e.refinement:
            errors.append(
                f"{e.id}: zero-test mode requires a bytecode refinement theorem (none declared)"
            )

        if e.status == "proven" and require_faithful and e.review_verdict != "FAITHFUL":
            errors.append(
                f"{e.id}: proven entry lacks independent FAITHFUL review (got {e.review_verdict})"
            )

        if e.status == "refuted":
            if not e.bug:
                errors.append(f"{e.id}: refuted without bug id")
            else:
                script = find_repro_script(bugs_dir, e.bug, exts)
                if script is None:
                    e.repro_passed = False
                    e.repro_detail = f"reproducer script not found for {e.bug} in {bugs_dir}"
                    errors.append(f"{e.id}: {e.repro_detail}")
                else:
                    ok_r, detail = run_reproducer(pack, script, e.bug)
                    e.repro_passed = ok_r
                    e.repro_detail = detail
                    if not ok_r:
                        errors.append(f"{e.id}: reproducer failed ({detail})")
            if require_faithful and e.review_verdict != "FAITHFUL":
                errors.append(
                    f"{e.id}: refuted entry lacks independent FAITHFUL review (got {e.review_verdict})"
                )

    return VerificationResult(
        ok=audit_ok and len(errors) == 0,
        pack_id=pack.pack_id,
        runtime_version=pack.runtime_version,
        audit_ok=audit_ok,
        audit_output=audit_output,
        zero_test=require_refinement,
        entries=entries,
        errors=errors,
    )


def format_certificate(res: VerificationResult) -> str:
    proven = [e for e in res.entries if e.status == "proven"]
    refuted = [e for e in res.entries if e.status == "refuted"]
    opened = [e for e in res.entries if e.status == "open"]
    status_banner = "VERIFIED" if res.ok else "FAILED"

    lines = [
        f"=== ROMI VERIFICATION CERTIFICATE [{status_banner}] ===",
        f"Language Pack : {res.pack_id} ({res.runtime_version})",
    ]
    if res.zero_test:
        lines.append("Verification Mode : zero-test (bytecode refinement, 0 per-function difftests)")
    lines += [
        f"Lean Audit    : {'PASS' if res.audit_ok else 'FAIL'}",
        f"Entries       : {len(proven)} proven, {len(refuted)} refuted, {len(opened)} open",
        "",
    ]
    if proven:
        lines.append("Proven Properties:")
        for e in proven:
            tags = ["PROVEN"]
            if e.refinement:
                tags.append("REFINED")
            tags.append(e.review_verdict)
            lines.append(
                f"  [{' | '.join(tags)}] {e.id} ({e.source_file} :: {', '.join(e.target_fns)})"
            )
            if e.statement:
                lines.append(f"    {e.statement}")
    if refuted:
        lines.append("Refuted Properties (Confirmed Runtime Bugs):")
        for e in refuted:
            rstat = "REPRODUCED" if e.repro_passed else "REPRO_FAILED"
            tags = ["REFUTED"]
            if e.refinement:
                tags.append("REFINED")
            tags.extend([rstat, e.review_verdict])
            lines.append(
                f"  [{' | '.join(tags)}] {e.id} (bug={e.bug})"
            )
            if e.statement:
                lines.append(f"    {e.statement}")
    if res.errors:
        lines.append("")
        lines.append("Failures:")
        for err in res.errors:
            lines.append(f"  - {err}")
    return "\n".join(lines)


def emit_regression_tests(workspace_dir: Path, res: VerificationResult, out_dir: Path) -> list[Path]:
    """Emit runnable pytest / Julia test files for every refuted bug in the workspace."""
    out_dir.mkdir(parents=True, exist_ok=True)
    bugs_dir = workspace_dir / "bugs"
    emitted: list[Path] = []
    for e in res.entries:
        if e.status != "refuted" or not e.bug:
            continue
        safe = re.sub(r"[^a-zA-Z0-9_]", "_", e.bug)
        if res.pack_id == "python":
            src_script = bugs_dir / f"{e.bug}.py"
            if not src_script.is_file():
                continue
            test_path = out_dir / f"test_{safe}.py"
            body = src_script.read_text(encoding="utf-8")
            test_code = (
                f'"""Auto-generated ROMI regression test for refuted property `{e.id}`."""\n'
                "import subprocess, sys\n"
                "from pathlib import Path\n\n"
                f"REPRO_SCRIPT = Path({str(src_script.resolve())!r})\n\n"
                f"def test_{safe}() -> None:\n"
                '    """Fails while the bug reproduces; passes once fixed."""\n'
                "    proc = subprocess.run([sys.executable, str(REPRO_SCRIPT)], capture_output=True, text=True)\n"
                "    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]\n"
                f'    assert not (proc.returncode == 0 and lines and lines[-1] == "REPRODUCED {e.bug}"), (\n'
                f'        "Bug {e.bug} still reproduces!\\n" + proc.stdout\n'
                "    )\n"
            )
            _ = body
            test_path.write_text(test_code, encoding="utf-8")
            emitted.append(test_path)
        elif res.pack_id == "julia":
            src_script = bugs_dir / f"{e.bug}.jl"
            if not src_script.is_file():
                continue
            test_path = out_dir / f"test_{safe}.jl"
            test_code = (
                f"# Auto-generated ROMI regression test for refuted property `{e.id}`\n"
                f'out = read(`julia {str(src_script.resolve())}`, String)\n'
                'lines = filter(!isempty, strip.(split(out, "\\n")))\n'
                f'@assert isempty(lines) || last(lines) != "REPRODUCED {e.bug}" "Bug {e.bug} still reproduces"\n'
            )
            test_path.write_text(test_code, encoding="utf-8")
            emitted.append(test_path)
    return emitted


def result_to_json(res: VerificationResult) -> str:
    return json.dumps(
        {
            "ok": res.ok,
            "pack_id": res.pack_id,
            "runtime_version": res.runtime_version,
            "audit_ok": res.audit_ok,
            "audit_output": res.audit_output,
            "errors": res.errors,
            "entries": [e.__dict__ for e in res.entries],
        },
        indent=2,
    )
