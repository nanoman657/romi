"""ROMI CLI entry point (`romi init|pack|extract|diff|audit|verify|repin`)."""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

from romi.audit import run_lean_audit
from romi.diff import run_differential_test
from romi.pack import ROMI_ROOT, check_pack, load_pack, sync_pack_cache
from romi.repin import run_repin
from romi.verify import emit_regression_tests, format_certificate, result_to_json, verify_workspace


def compose_prompt(template_path: Path, pitfalls_path: Path, pack_name: str) -> str:
    base = template_path.read_text(encoding="utf-8")
    pitfalls = pitfalls_path.read_text(encoding="utf-8").strip()
    return f"{base.rstrip()}\n\n---\n\n## Language Pack Addendum ({pack_name})\n\n{pitfalls}\n"


def cmd_init(args: argparse.Namespace) -> int:
    pack = load_pack(args.pack)
    ws = Path(args.dir).resolve()
    lean_dir = ws / "lean"
    bugs_dir = ws / "bugs"
    lean_dir.mkdir(parents=True, exist_ok=True)
    bugs_dir.mkdir(parents=True, exist_ok=True)
    (lean_dir / "UserModels").mkdir(exist_ok=True)

    toolchain = pack.toolchain_file.read_text(encoding="utf-8").strip()
    (lean_dir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")

    romi_lean = (ROMI_ROOT / "lean").resolve()
    pack_lean = pack.lean_dir.resolve()
    lakefile = (
        'name = "RomiWorkspace"\n'
        'defaultTargets = ["UserModels"]\n\n'
        "[[require]]\n"
        'name = "Romi"\n'
        f'path = "{romi_lean.as_posix()}"\n\n'
        "[[require]]\n"
        f'name = "{pack.package_name}"\n'
        f'path = "{pack_lean.as_posix()}"\n\n'
        "[[lean_lib]]\n"
        'name = "UserModels"\n'
        'roots = ["UserModels"]\n'
        'moreLeanArgs = ["-M4000"]\n'
    )
    (lean_dir / "lakefile.toml").write_text(lakefile, encoding="utf-8")

    (lean_dir / "UserModels.lean").write_text(
        "import Romi.Registry\n\n"
        "namespace UserModels\n\n"
        "def entries : List Romi.Registry.Entry := []\n\n"
        "end UserModels\n",
        encoding="utf-8",
    )

    (lean_dir / "Audit.lean").write_text(
        "import Romi.Audit\n"
        "import UserModels\n\n"
        "#eval Romi.Audit.runAudit UserModels.entries\n",
        encoding="utf-8",
    )

    (ws / "review.tsv").write_text(
        "file\tline\tname\tentry\tverdict\tmirror\tproperty\tsettled\treason\n",
        encoding="utf-8",
    )

    prompts_dir = Path(__file__).resolve().parent / "prompts"
    (ws / "SKILL.md").write_text(
        compose_prompt(prompts_dir / "SKILL.md", pack.pitfalls_path, pack.display_name),
        encoding="utf-8",
    )
    (ws / "REVIEW_PROMPT.md").write_text(
        compose_prompt(prompts_dir / "REVIEW_PROMPT.md", pack.pitfalls_path, pack.display_name),
        encoding="utf-8",
    )

    ws_cfg = (
        "schema_version = 1\n\n"
        "[pack]\n"
        f'id = "{pack.pack_id}"\n'
        f'display_name = "{pack.display_name}"\n'
        f'path = "{pack.root.as_posix()}"\n'
    )
    (ws / "romi.toml").write_text(ws_cfg, encoding="utf-8")

    print(f"Initialized ROMI workspace in {ws} for pack '{pack.pack_id}' ({pack.display_name})")
    print(f"  Toolchain : {toolchain}")
    print(f"  Pack root : {pack.root}")
    return 0


def cmd_pack_check(args: argparse.Namespace) -> int:
    ok, errors, warnings = check_pack(args.path)
    for w in warnings:
        print(f"WARN  {w}")
    for e in errors:
        print(f"FAIL  {e}", file=sys.stderr)
    if ok:
        pack = load_pack(args.path)
        print(f"PASS  Language Pack '{pack.pack_id}' ({pack.display_name}) conforms to ROMI spec v1")
        return 0
    return 1


def cmd_pack_sync(args: argparse.Namespace) -> int:
    pack = load_pack(args.pack)
    areas = [a.strip() for a in args.areas.split(",") if a.strip()]
    dest = Path(args.dest).resolve()
    sync_pack_cache(pack, areas=areas, dest=dest, manifest=args.manifest, base_url=args.base_url)
    return 0


def cmd_extract(args: argparse.Namespace) -> int:
    pack = load_pack(args.pack)
    cmd = pack.adapter_cmd("extract") + [args.target]
    if args.human:
        cmd.append("--human")
    proc = subprocess.run(cmd, cwd=pack.root)
    return proc.returncode


def cmd_diff(args: argparse.Namespace) -> int:
    pack = load_pack(args.pack)
    cases = [json.loads(ln) for ln in Path(args.cases_file).read_text(encoding="utf-8").splitlines() if ln.strip()]
    lean_cmd = args.lean_cmd.split()
    runtime_cmd = pack.adapter_cmd("diff_runner") + ["--target", args.target]
    report = run_differential_test(lean_cmd=lean_cmd, runtime_cmd=runtime_cmd, lean_cases=cases)
    for fn, (n, good) in sorted(report.by_fn.items()):
        print(f"{fn:24s} {good}/{n}")
    for mm in report.mismatches:
        print(
            f"MISMATCH #{mm['index']}: case={json.dumps(mm['case'])}\n"
            f"  runtime: {json.dumps(mm['runtime'])}\n"
            f"  lean:    {json.dumps(mm['lean'])}",
            file=sys.stderr,
        )
    print(f"ROMI DIFF: {report.agreed}/{report.total} agree")
    return 0 if report.ok else 1


def cmd_audit(args: argparse.Namespace) -> int:
    ws = Path(args.dir).resolve()
    lean_dir = ws / "lean" if (ws / "lean" / "lakefile.toml").is_file() else ws
    ok, output = run_lean_audit(lean_dir)
    if output:
        print(output)
    return 0 if ok else 1


def cmd_verify(args: argparse.Namespace) -> int:
    ws = Path(args.dir).resolve()
    res = verify_workspace(ws, require_faithful=not args.allow_unreviewed)
    if args.emit_tests:
        emitted = emit_regression_tests(ws, res, Path(args.emit_tests).resolve())
        for p in emitted:
            print(f"Emitted regression test: {p}", file=sys.stderr)
    if args.json:
        print(result_to_json(res))
    else:
        print(format_certificate(res))
    return 0 if res.ok else 1


def cmd_repin(args: argparse.Namespace) -> int:
    ws = Path(args.dir).resolve()
    rep = run_repin(ws, targets=args.targets, write_lock=args.write)
    changed = 0
    for target, info in sorted(rep.items()):
        st = info["status"]
        if st in ("CHANGED", "MISSING"):
            changed += 1
        extra = f", bc={info['bytecode_sha256']}" if info.get("bytecode_sha256") else ""
        print(f"{st:10s} {target} (sha={info.get('sha256', '-')}{extra})")
    return 1 if (changed and not args.write) else 0


def cmd_emit_bytecode(args: argparse.Namespace) -> int:
    from romi.bytecode import DEFAULT_PYLEAN_ROOT, emit_bytecode_file

    pylean_root = Path(args.pylean_root).resolve() if args.pylean_root else DEFAULT_PYLEAN_ROOT
    info = emit_bytecode_file(
        target=args.target,
        output_path=Path(args.output).resolve(),
        namespace=args.namespace,
        pylean_root=pylean_root,
        python=args.python,
        allow_mismatch=args.allow_version_mismatch,
    )
    print(json.dumps(info, indent=2))
    return 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="romi", description="ROMI language-agnostic Lean 4 formal verifier")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_init = sub.add_parser("init", help="Initialize a .romi verification workspace")
    p_init.add_argument("--pack", required=True, help="Pack id or path to Language Pack directory")
    p_init.add_argument("--dir", default=".romi", help="Workspace directory (default: .romi)")
    p_init.set_defaults(func=cmd_init)

    p_pack = sub.add_parser("pack", help="Manage and validate ROMI Language Packs")
    psub = p_pack.add_subparsers(dest="pack_cmd", required=True)

    p_check = psub.add_parser("check", help="Validate a Language Pack against the ROMI spec")
    p_check.add_argument("path", help="Pack id or path to Language Pack directory")
    p_check.set_defaults(func=cmd_pack_check)

    p_sync = psub.add_parser("sync", help="Fetch and SHA-256 verify per-area .olean tarballs")
    p_sync.add_argument("--pack", required=True)
    p_sync.add_argument("--manifest", required=True)
    p_sync.add_argument("--areas", required=True)
    p_sync.add_argument("--dest", required=True)
    p_sync.add_argument("--base-url", default=None)
    p_sync.set_defaults(func=cmd_pack_sync)

    p_ext = sub.add_parser("extract", help="Extract function source and resolve Language Pack dependencies")
    p_ext.add_argument("--pack", required=True)
    p_ext.add_argument("target", help="<file>::<qualname>")
    p_ext.add_argument("--human", action="store_true")
    p_ext.set_defaults(func=cmd_extract)

    p_diff = sub.add_parser("diff", help="Run JSONL differential test between Lean model and real runtime")
    p_diff.add_argument("--pack", required=True)
    p_diff.add_argument("--target", required=True, help="<file>::<qualname>")
    p_diff.add_argument("--lean-cmd", required=True, help="Command running the Lean JSONL driver")
    p_diff.add_argument("--cases-file", required=True, help="Path to JSONL test cases")
    p_diff.set_defaults(func=cmd_diff)

    p_audit = sub.add_parser("audit", help="Run forbidden-token scan, lake build, and Audit.lean")
    p_audit.add_argument("--dir", default=".romi")
    p_audit.set_defaults(func=cmd_audit)

    p_ver = sub.add_parser("verify", help="Run full verification gate and print Verification Certificate")
    p_ver.add_argument("--dir", default=".romi")
    p_ver.add_argument("--json", action="store_true")
    p_ver.add_argument("--allow-unreviewed", action="store_true")
    p_ver.add_argument("--emit-tests", default=None, help="Directory to write regression tests for refuted bugs")
    p_ver.set_defaults(func=cmd_verify)

    p_rep = sub.add_parser("repin", help="Detect source changes in verified functions")
    p_rep.add_argument("--dir", default=".romi")
    p_rep.add_argument("--write", action="store_true", help="Update repin-lock.json")
    p_rep.add_argument("targets", nargs="*")
    p_rep.set_defaults(func=cmd_repin)

    p_ebc = sub.add_parser("emit-bytecode", help="Emit unspecialized CPython 3.15.2 bytecode as a Lean file")
    p_ebc.add_argument("target", help="<file.py>::<qualname[,qualname2...]> (or <file.py> for module)")
    p_ebc.add_argument("-o", "--output", required=True, help="Output .lean file path")
    p_ebc.add_argument("--namespace", default=None, help="Lean namespace (default: UserBytecode.<Stem>)")
    p_ebc.add_argument("--pylean-root", default=None, help="Path to python-formalization checkout")
    p_ebc.add_argument("--python", default=None, help="Explicit path to python3.15 executable")
    p_ebc.add_argument("--allow-version-mismatch", action="store_true")
    p_ebc.set_defaults(func=cmd_emit_bytecode)

    return ap


def main(argv: list[str] | None = None) -> None:
    parser = build_parser()
    args = parser.parse_args(argv)
    sys.exit(args.func(args))


if __name__ == "__main__":
    main()
