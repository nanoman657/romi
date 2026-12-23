#!/usr/bin/env python3
"""Option C per-area .olean cache manager for the JuliaLean ROMI Language Pack."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.parse
import urllib.request
from pathlib import Path

PACK_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = PACK_ROOT / "lean"
JULIALEAN_DIR = LEAN_DIR / "JuliaLean"
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def scan_partitions() -> tuple[dict[str, list[str]], dict[str, list[str]], list[tuple[str, str]]]:
    area_names = sorted(d.name for d in JULIALEAN_DIR.iterdir() if d.is_dir())
    area_set = set(area_names)
    partitions: dict[str, list[str]] = {a: [] for a in ["Core"] + area_names}
    imports_by_mod: dict[str, list[str]] = {}
    mod_to_area: dict[str, str] = {}
    violations: list[tuple[str, str]] = []

    for path in sorted(JULIALEAN_DIR.rglob("*.lean")):
        rel = path.relative_to(LEAN_DIR)
        mod = ".".join(rel.with_suffix("").parts)
        if mod == "JuliaLean.Core":
            area = "Core"
        else:
            parts = mod.split(".")
            if len(parts) >= 2 and parts[0] == "JuliaLean" and parts[1] in area_set:
                area = parts[1]
            else:
                continue
        partitions[area].append(mod)
        mod_to_area[mod] = area
        imps: list[str] = []
        for line in path.read_text(encoding="utf-8").splitlines():
            m = IMPORT_RE.match(line)
            if not m:
                continue
            imp = m.group(1)
            imps.append(imp)
            if imp == "JuliaLean":
                violations.append((mod, imp))
        imports_by_mod[mod] = imps

    direct: dict[str, set[str]] = {a: set() for a in partitions}
    for mod, imps in imports_by_mod.items():
        src = mod_to_area[mod]
        for imp in imps:
            dst = mod_to_area.get(imp)
            if dst is not None and dst != src:
                direct[src].add(dst)

    deps: dict[str, list[str]] = {}
    for a in sorted(partitions):
        visited: set[str] = set()
        stack = list(direct[a])
        while stack:
            cur = stack.pop()
            if cur == a or cur in visited:
                continue
            visited.add(cur)
            stack.extend(direct.get(cur, ()))
        deps[a] = sorted(visited)
    return partitions, deps, violations


def cmd_plan(args: argparse.Namespace) -> int:
    partitions, deps, violations = scan_partitions()
    if violations:
        for mod, imp in violations:
            print(f"ERROR: barrel import violation: {mod} imports {imp}", file=sys.stderr)
        return 1
    print(f"Partitions: {len(partitions)} (Core + {len(partitions) - 1} areas)")
    for a in sorted(partitions):
        print(f"{a:16s} | {len(partitions[a]):4d} | {', '.join(deps[a]) or '(none)'}")
    return 0


def cmd_pack(args: argparse.Namespace) -> int:
    build_dir = args.build_dir.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    partitions, deps, violations = scan_partitions()
    if violations:
        return 1
    fmt = "gz" if args.format in ("gz", "auto") and not shutil.which("zstd") else args.format
    if fmt == "auto":
        fmt = "zst"
    packed: dict[str, dict] = {}
    for area in sorted(partitions):
        files: list[Path] = []
        for mod in partitions[area]:
            rel = Path(*mod.split("."))
            for ext in (".olean", ".ilean"):
                p = build_dir / rel.with_suffix(ext)
                if p.exists():
                    files.append(p)
        if not files:
            continue
        fname = f"area-{area}.tar.{fmt}"
        arc = out_dir / fname
        if fmt == "gz":
            with tarfile.open(arc, "w:gz") as tf:
                for f in sorted(files):
                    tf.add(f, arcname=f.relative_to(build_dir).as_posix())
        else:
            with arc.open("wb") as out_f:
                zp = subprocess.Popen(["zstd", "-q", "-c"], stdin=subprocess.PIPE, stdout=out_f)
                assert zp.stdin is not None
                with tarfile.open(fileobj=zp.stdin, mode="w|") as tf:
                    for f in sorted(files):
                        tf.add(f, arcname=f.relative_to(build_dir).as_posix())
                zp.stdin.close()
                if zp.wait() != 0:
                    return 1
        packed[area] = {
            "filename": fname,
            "sha256": sha256_file(arc),
            "size_bytes": arc.stat().st_size,
            "deps": [d for d in deps[area]],
            "module_count": len(partitions[area]),
        }
    manifest = {
        "schema_version": 1,
        "pack_id": "julia",
        "package_name": "JuliaLean",
        "toolchain": (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "git_sha": args.git_sha or "local",
        "arch": platform.machine(),
        "format": fmt,
        "areas": packed,
    }
    mp = out_dir / "cache-manifest.json"
    mp.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (out_dir / "cache-manifest.json.sha256").write_text(
        f"{sha256_file(mp)}  cache-manifest.json\n", encoding="utf-8"
    )
    print(f"Packed {len(packed)} JuliaLean area(s) into {out_dir}")
    return 0


def cmd_sync(args: argparse.Namespace) -> int:
    ref = args.manifest
    is_url = urllib.parse.urlparse(ref).scheme in ("http", "https", "file")
    data = urllib.request.urlopen(ref).read() if is_url else Path(ref).read_bytes()
    manifest = json.loads(data.decode("utf-8"))
    m_areas = manifest["areas"]
    fmt = manifest.get("format", "gz")
    req = [a.strip() for a in args.areas.split(",") if a.strip()] or ["Core"]
    visited: set[str] = set()
    stack = list(req) + (["Core"] if "Core" in m_areas else [])
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        stack.extend(d for d in m_areas[cur].get("deps", ()) if d in m_areas and d not in visited)
    base = args.base_url or (ref.rsplit("/", 1)[0] if is_url else str(Path(ref).resolve().parent))
    dest = args.dest.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        for area in sorted(visited):
            info = m_areas[area]
            fn = info["filename"]
            src = (base.rstrip("/") + "/" + fn) if urllib.parse.urlparse(base).scheme in ("http", "https", "file") else str(Path(base) / fn)
            raw = urllib.request.urlopen(src).read() if urllib.parse.urlparse(src).scheme in ("http", "https", "file") else Path(src).read_bytes()
            lp = Path(tmp) / fn
            lp.write_bytes(raw)
            if sha256_file(lp) != info["sha256"]:
                print(f"error: SHA-256 mismatch for {fn}", file=sys.stderr)
                return 1
            if fmt == "gz":
                with tarfile.open(lp, "r:gz") as tf:
                    tf.extractall(dest, filter="data")
            else:
                raw_tar = subprocess.check_output(["zstd", "-d", "-c", str(lp)])
                with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as tf:
                    tf.extractall(dest, filter="data")
    print(f"Synced {len(visited)} JuliaLean area(s) -> {dest}")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p1 = sub.add_parser("plan")
    p1.set_defaults(func=cmd_plan)
    p2 = sub.add_parser("pack")
    p2.add_argument("--build-dir", type=Path, required=True)
    p2.add_argument("--out-dir", type=Path, required=True)
    p2.add_argument("--format", choices=["auto", "zst", "gz"], default="auto")
    p2.add_argument("--git-sha", default="local")
    p2.set_defaults(func=cmd_pack)
    p3 = sub.add_parser("sync")
    p3.add_argument("--manifest", required=True)
    p3.add_argument("--areas", required=True)
    p3.add_argument("--dest", type=Path, required=True)
    p3.add_argument("--base-url", default=None)
    p3.set_defaults(func=cmd_sync)
    args = ap.parse_args()
    sys.exit(args.func(args))


if __name__ == "__main__":
    main()
