"""Zero-escape Lean audit runner and forbidden-token scanner for ROMI workspaces."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+)?axiom\b")),
]


@dataclass
class TokenHit:
    file: Path
    line: int
    token: str
    snippet: str


def strip_lean_comments_and_strings(text: str) -> list[str]:
    """Strip `--` line comments, nested `/- ... -/` block comments, and double-quoted strings,
    preserving exact 1-indexed line breaks."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out).splitlines()


def scan_forbidden_tokens(lean_dir: Path, exclude_names: set[str] | None = None) -> list[TokenHit]:
    exclude = exclude_names or {"Audit.lean"}
    hits: list[TokenHit] = []
    for path in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in path.parts or path.name in exclude:
            continue
        raw_lines = path.read_text(encoding="utf-8").splitlines()
        cleaned = strip_lean_comments_and_strings("\n".join(raw_lines))
        for lineno, line in enumerate(cleaned, 1):
            for label, pat in FORBIDDEN_PATTERNS:
                if pat.search(line):
                    hits.append(
                        TokenHit(
                            file=path,
                            line=lineno,
                            token=label,
                            snippet=raw_lines[lineno - 1].strip(),
                        )
                    )
    return hits


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    raise FileNotFoundError("lake not found on PATH or in ~/.elan/bin; install elan/Lean 4 first")


def run_lean_audit(lean_dir: Path, build_targets: list[str] | None = None) -> tuple[bool, str]:
    """Run forbidden-token scan, then `lake build [targets]` && `lake env lean Audit.lean`."""
    hits = scan_forbidden_tokens(lean_dir)
    if hits:
        lines = ["Forbidden token(s) found:"]
        for h in hits:
            lines.append(f"  {h.file}:{h.line}: {h.token} -> {h.snippet}")
        return False, "\n".join(lines)

    lake = find_lake()
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    build_cmd = [lake, "build"] + (build_targets or [])
    bproc = subprocess.run(build_cmd, cwd=lean_dir, env=env, capture_output=True, text=True)
    if bproc.returncode != 0:
        return False, f"`{' '.join(build_cmd)}` failed:\n{bproc.stdout}\n{bproc.stderr}".strip()

    audit_file = lean_dir / "Audit.lean"
    if not audit_file.is_file():
        return False, f"Audit.lean not found in {lean_dir}"

    aproc = subprocess.run(
        [lake, "env", "lean", "Audit.lean"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    combined = (aproc.stdout + "\n" + aproc.stderr).strip()
    return aproc.returncode == 0, combined
