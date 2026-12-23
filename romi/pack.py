"""Language Pack loading, validation (`romi pack check`), and cache sync (`romi pack sync`)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ROMI_ROOT = Path(__file__).resolve().parent.parent


@dataclass
class LanguagePack:
    root: Path
    manifest: dict[str, Any]

    @property
    def pack_id(self) -> str:
        return str(self.manifest["pack"]["id"])

    @property
    def display_name(self) -> str:
        return str(self.manifest["pack"]["display_name"])

    @property
    def runtime_version(self) -> str:
        return str(self.manifest["pack"]["runtime_version"])

    @property
    def package_name(self) -> str:
        return str(self.manifest["lean"]["package_name"])

    @property
    def lean_dir(self) -> Path:
        return (self.root / self.manifest["lean"]["lean_dir"]).resolve()

    @property
    def toolchain_file(self) -> Path:
        return (self.root / self.manifest["lean"]["toolchain_file"]).resolve()

    @property
    def index_path(self) -> Path:
        return self.root / "romi-index.json"

    @property
    def pitfalls_path(self) -> Path:
        return (self.root / self.manifest["prompts"]["language_pitfalls"]).resolve()

    @property
    def review_addendum_path(self) -> Path | None:
        p = self.manifest.get("prompts", {}).get("review_addendum")
        return (self.root / p).resolve() if p else None

    def _resolve_exe(self, exe: str) -> str:
        if exe == "python3":
            return sys.executable
        import shutil
        found = shutil.which(exe)
        if found:
            return found
        for extra_dir in (Path.home() / ".juliaup" / "bin", Path.home() / ".elan" / "bin"):
            cand = extra_dir / exe
            if cand.is_file():
                return str(cand)
        return exe

    def adapter_cmd(self, name: str) -> list[str]:
        adapters = self.manifest.get("adapters", {})
        if name not in adapters:
            raise KeyError(f"pack {self.pack_id!r} does not define adapter {name!r}")
        raw = list(adapters[name])
        resolved: list[str] = []
        for idx, tok in enumerate(raw):
            if idx == 0:
                resolved.append(self._resolve_exe(tok))
            elif idx > 0 and not tok.startswith("-") and "{" not in tok:
                cand = self.root / tok
                resolved.append(str(cand) if cand.exists() else tok)
            else:
                resolved.append(tok)
        return resolved

    def repro_cmd(self, script_path: Path) -> list[str]:
        raw = list(self.manifest["adapters"]["repro_cmd"])
        out: list[str] = []
        for idx, tok in enumerate(raw):
            if idx == 0:
                out.append(self._resolve_exe(tok))
            else:
                out.append(tok.replace("{script}", str(script_path)))
        return out


def resolve_pack_path(pack_ref: str) -> Path:
    p = Path(pack_ref).expanduser()
    if p.exists():
        return p.resolve()
    builtin = ROMI_ROOT / "packs" / pack_ref
    if (builtin / "romi-pack.toml").exists():
        return builtin.resolve()
    # Convenience lookup for sibling checkouts (e.g., ../python-formalization).
    sibling_map = {
        "python": ROMI_ROOT.parent / "python-formalization",
        "py": ROMI_ROOT.parent / "python-formalization",
        "julia": ROMI_ROOT / "packs" / "julia",
    }
    if pack_ref in sibling_map and (sibling_map[pack_ref] / "romi-pack.toml").exists():
        return sibling_map[pack_ref].resolve()
    env_dirs = os.environ.get("ROMI_PACK_PATH", "")
    for d in env_dirs.split(os.pathsep):
        if not d:
            continue
        cand = Path(d) / pack_ref
        if (cand / "romi-pack.toml").exists():
            return cand.resolve()
    raise FileNotFoundError(
        f"cannot locate ROMI Language Pack {pack_ref!r}; pass a path to a directory containing romi-pack.toml"
    )


def load_pack(pack_ref: str | Path) -> LanguagePack:
    root = pack_ref.resolve() if isinstance(pack_ref, Path) else resolve_pack_path(pack_ref)
    manifest_path = root / "romi-pack.toml"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"romi-pack.toml not found in {root}")
    manifest = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    return LanguagePack(root=root, manifest=manifest)


def check_pack(pack_ref: str | Path) -> tuple[bool, list[str], list[str]]:
    """Validate a Language Pack against Section 4 of the ROMI Language Pack Spec.

    Returns (ok, errors, warnings).
    """
    errors: list[str] = []
    warnings: list[str] = []
    try:
        pack = load_pack(pack_ref)
    except Exception as exc:
        return False, [str(exc)], []

    m = pack.manifest
    if m.get("schema_version") != 1:
        errors.append(f"romi-pack.toml: schema_version must be 1, got {m.get('schema_version')!r}")

    for section, req_keys in [
        ("pack", ["id", "display_name", "language_extensions", "runtime_version"]),
        ("lean", ["package_name", "lean_dir", "toolchain_file", "core_module"]),
        ("cache", ["mode", "manifest_url_template", "area_url_template"]),
        ("adapters", ["extract", "diff_runner", "repro_cmd"]),
        ("prompts", ["language_pitfalls"]),
    ]:
        sec = m.get(section)
        if not isinstance(sec, dict):
            errors.append(f"romi-pack.toml: missing [{section}] section")
            continue
        for key in req_keys:
            if key not in sec:
                errors.append(f"romi-pack.toml: missing [{section}].{key}")

    if errors:
        return False, errors, warnings

    if not pack.lean_dir.is_dir():
        errors.append(f"lean_dir does not exist: {pack.lean_dir}")
    if not pack.toolchain_file.is_file():
        errors.append(f"toolchain_file does not exist: {pack.toolchain_file}")
    if not pack.pitfalls_path.is_file():
        errors.append(f"language_pitfalls file does not exist: {pack.pitfalls_path}")

    for aname in ("extract", "diff_runner", "gen_index", "pack_cache"):
        if aname in m.get("adapters", {}):
            cmd = pack.adapter_cmd(aname)
            if len(cmd) >= 2 and not Path(cmd[1]).exists():
                errors.append(f"adapter {aname} script not found: {cmd[1]}")

    # Check romi-index.json
    if not pack.index_path.is_file():
        errors.append(f"romi-index.json missing in {pack.root}")
    else:
        try:
            idx = json.loads(pack.index_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"romi-index.json invalid JSON: {exc}")
            idx = None
        if isinstance(idx, dict):
            if idx.get("schema_version") != 1:
                errors.append(f"romi-index.json: schema_version must be 1")
            if idx.get("pack_id") != pack.pack_id:
                errors.append(
                    f"romi-index.json pack_id {idx.get('pack_id')!r} != manifest {pack.pack_id!r}"
                )
            areas = idx.get("areas", {})
            symbols = idx.get("symbols", {})
            if not areas:
                errors.append("romi-index.json: no areas listed")
            if not symbols:
                warnings.append("romi-index.json: 0 symbols indexed")
            missing_mods = 0
            bad_req_areas = 0
            for sym, info in symbols.items():
                mod = info.get("lean_module")
                if mod:
                    mod_file = pack.lean_dir / Path(*mod.split(".")).with_suffix(".lean")
                    if not mod_file.is_file():
                        missing_mods += 1
                for req in info.get("required_areas", ()):
                    if req not in areas:
                        bad_req_areas += 1
            if missing_mods:
                errors.append(f"romi-index.json: {missing_mods} symbol(s) point to missing .lean files")
            if bad_req_areas:
                errors.append(f"romi-index.json: {bad_req_areas} unknown required_areas reference(s)")
            bad_barrels = idx.get("stats", {}).get("bad_barrel_imports", [])
            if bad_barrels:
                warnings.append(
                    f"romi-index.json reports {len(bad_barrels)} cross-area barrel import(s): {bad_barrels[:3]}"
                )

    # Check pack_cache plan if adapter exists
    if "pack_cache" in m.get("adapters", {}):
        cmd = pack.adapter_cmd("pack_cache") + ["plan"]
        proc = subprocess.run(cmd, cwd=pack.root, capture_output=True, text=True)
        if proc.returncode != 0:
            errors.append(f"pack_cache plan failed: {proc.stderr.strip() or proc.stdout.strip()}")

    return len(errors) == 0, errors, warnings


def sync_pack_cache(
    pack: LanguagePack,
    areas: list[str],
    dest: Path,
    manifest: str,
    base_url: str | None = None,
) -> None:
    cmd = pack.adapter_cmd("pack_cache") + [
        "sync",
        "--manifest", manifest,
        "--areas", ",".join(areas),
        "--dest", str(dest),
    ]
    if base_url:
        cmd.extend(["--base-url", base_url])
    subprocess.run(cmd, cwd=pack.root, check=True)
