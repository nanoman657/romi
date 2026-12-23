"""Incremental function repinning (`romi repin`) across source changes."""

from __future__ import annotations

import hashlib
import json
import subprocess
import tomllib
from pathlib import Path

from romi.pack import load_pack


def hash_source(text: str) -> str:
    norm = "\n".join(line.rstrip() for line in text.strip().splitlines())
    return hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]


def run_repin(workspace_dir: Path, targets: list[str], write_lock: bool = False) -> dict[str, dict]:
    cfg = tomllib.loads((workspace_dir / "romi.toml").read_text(encoding="utf-8"))
    pack = load_pack(cfg["pack"]["path"])
    lock_path = workspace_dir / "repin-lock.json"
    old_lock: dict[str, dict] = (
        json.loads(lock_path.read_text(encoding="utf-8")) if lock_path.is_file() else {}
    )

    if not targets:
        targets = sorted(old_lock.keys())

    new_lock: dict[str, dict] = {}
    report: dict[str, dict] = {}
    extract_cmd = pack.adapter_cmd("extract")

    for target in targets:
        proc = subprocess.run(
            extract_cmd + [target],
            cwd=pack.root,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            report[target] = {"status": "MISSING", "detail": proc.stderr.strip()}
            continue
        info = json.loads(proc.stdout)
        digest = hash_source(info["source"])
        rec = {
            "sha256": digest,
            "start_line": info["start_line"],
            "end_line": info["end_line"],
        }
        if pack.pack_id == "python" and "::" in target:
            try:
                from romi.bytecode import bytecode_sha256, dump_bytecode_json
                fp, qp = target.split("::", 1)
                bc_payload = dump_bytecode_json(Path(fp), [q.strip() for q in qp.split(",") if q.strip()])
                rec["bytecode_sha256"] = bytecode_sha256(bc_payload)
            except Exception:
                pass
        new_lock[target] = rec
        if target not in old_lock:
            report[target] = {"status": "NEW", **rec}
        elif old_lock[target]["sha256"] == digest and old_lock[target].get("bytecode_sha256") == rec.get("bytecode_sha256"):
            moved = (
                old_lock[target]["start_line"] != rec["start_line"]
                or old_lock[target]["end_line"] != rec["end_line"]
            )
            report[target] = {"status": "MOVED" if moved else "UNCHANGED", **rec}
        else:
            report[target] = {
                "status": "CHANGED",
                "old_sha256": old_lock[target]["sha256"],
                **rec,
            }

    if write_lock:
        lock_path.write_text(json.dumps(new_lock, indent=2) + "\n", encoding="utf-8")

    return report
