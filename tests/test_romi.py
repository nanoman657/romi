"""Pytest integration suite for ROMI Core CLI, Language Packs, audit, diff, verify, and repin."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import textwrap
from pathlib import Path

import pytest

from romi.audit import scan_forbidden_tokens
from romi.diff import results_agree
from romi.pack import check_pack, load_pack

ROMI_ROOT = Path(__file__).resolve().parent.parent
PYLEAN_PACK = ROMI_ROOT.parent / "python-formalization"
JULIA_PACK = ROMI_ROOT / "packs" / "julia"


def test_python_pack_conforms() -> None:
    ok, errors, _warnings = check_pack(PYLEAN_PACK)
    assert ok, f"PyLean pack check failed: {errors}"


def test_julia_pack_conforms() -> None:
    ok, errors, _warnings = check_pack(JULIA_PACK)
    assert ok, f"JuliaLean pack check failed: {errors}"


def test_forbidden_token_scanner_ignores_comments_and_strings(tmp_path: Path) -> None:
    good = tmp_path / "Good.lean"
    good.write_text(
        '-- sorry admit native_decide bv_decide\n'
        '/- nested /- sorry -/ @[extern "foo"] implemented_by -/\n'
        'def msg : String := "sorry bv_decide axiom"\n'
        'theorem ok : 1 + 1 = 2 := rfl\n',
        encoding="utf-8",
    )
    assert scan_forbidden_tokens(tmp_path) == []

    bad = tmp_path / "Bad.lean"
    bad.write_text(
        "theorem oops : True := by sorry\n"
        "axiom fake : False\n",
        encoding="utf-8",
    )
    hits = scan_forbidden_tokens(tmp_path)
    tokens = {h.token for h in hits}
    assert "sorry" in tokens
    assert "axiom" in tokens


def test_diff_agreement_semantics() -> None:
    assert results_agree({"ok": [1, 2]}, {"ok": [1, 2]})
    assert not results_agree({"ok": 1}, {"ok": 2})
    assert results_agree({"exc": "ValueError", "msg": "bad"}, {"exc": "ValueError", "msg": "bad"})
    assert results_agree({"exc": "ValueError", "msg": "formatted 123"}, {"exc": "ValueError", "msg": "~formatted"})
    assert not results_agree({"exc": "ValueError", "msg": "a"}, {"exc": "TypeError", "msg": "a"})
    assert not results_agree({"ok": 1}, {"internal_error": "modelFuel"})


def test_cli_init_extract_repin_python(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    proc = subprocess.run(
        ["romi", "init", "--pack", str(PYLEAN_PACK), "--dir", str(ws)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "Initialized ROMI workspace" in proc.stdout
    assert (ws / "romi.toml").is_file()
    assert (ws / "SKILL.md").is_file()
    assert (ws / "REVIEW_PROMPT.md").is_file()
    assert (ws / "lean" / "Audit.lean").is_file()

    sample = tmp_path / "app.py"
    sample.write_text(
        textwrap.dedent(
            """\
            import ipaddress

            def overlaps(a: str, b: str) -> bool:
                \"\"\"Check CIDR overlap.\"\"\"
                return ipaddress.IPv4Network(a).overlaps(ipaddress.IPv4Network(b))
            """
        ),
        encoding="utf-8",
    )
    ext = subprocess.run(
        ["romi", "extract", "--pack", str(PYLEAN_PACK), f"{sample}::overlaps"],
        capture_output=True,
        text=True,
        check=True,
    )
    info = json.loads(ext.stdout)
    assert "PyLean.Ipaddress.Model" in info["recommended_imports"]

    # Repin lock creation -> unchanged -> changed detection
    subprocess.run(
        ["romi", "repin", "--dir", str(ws), "--write", f"{sample}::overlaps"],
        check=True,
        capture_output=True,
        text=True,
    )
    unch = subprocess.run(
        ["romi", "repin", "--dir", str(ws)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "UNCHANGED" in unch.stdout

    sample.write_text(
        sample.read_text(encoding="utf-8").replace("overlaps(ipaddress", "subnet_of(ipaddress"),
        encoding="utf-8",
    )
    chg = subprocess.run(
        ["romi", "repin", "--dir", str(ws)],
        capture_output=True,
        text=True,
    )
    assert chg.returncode == 1
    assert "CHANGED" in chg.stdout


def test_cli_init_extract_julia(tmp_path: Path) -> None:
    ws = tmp_path / "jws"
    subprocess.run(
        ["romi", "init", "--pack", str(JULIA_PACK), "--dir", str(ws)],
        capture_output=True,
        text=True,
        check=True,
    )
    sample = tmp_path / "demo.jl"
    sample.write_text(
        '"""\nReverse a step range.\n"""\n'
        "function rev_len(a, st, b)\n"
        "    r = StepRange(a, st, b)\n"
        "    return length(reverse(r))\n"
        "end\n",
        encoding="utf-8",
    )
    ext = subprocess.run(
        ["romi", "extract", "--pack", str(JULIA_PACK), f"{sample}::rev_len"],
        capture_output=True,
        text=True,
        check=True,
    )
    info = json.loads(ext.stdout)
    assert "JuliaLean.Range.Model" in info["recommended_imports"]
    assert "Range" in info["required_areas"]


def test_parse_workspace_registry_with_braces_in_strings(tmp_path: Path) -> None:
    from romi.verify import parse_workspace_registry

    reg = tmp_path / "UserModels.lean"
    reg.write_text(
        'def entries := [\n'
        '  { id := "brace-entry"\n'
        '    sourceFile := "demo.jl"\n'
        '    targetFns := ["Base._reverse"]\n'
        '    statement := "Reversing StepRange{Int8, Int8} preserves {count}."\n'
        '    status := .refuted\n'
        '    bug := some "brace-bug" }\n'
        ']\n',
        encoding="utf-8",
    )
    entries = parse_workspace_registry(tmp_path)
    assert len(entries) == 1
    assert entries[0].id == "brace-entry"
    assert entries[0].status == "refuted"
    assert entries[0].bug == "brace-bug"


def test_showcase_python_verify_and_emit_tests(tmp_path: Path) -> None:
    emitted = tmp_path / "repro_tests"
    proc = subprocess.run(
        ["romi", "verify", "--dir", str(ROMI_ROOT / "showcase" / "python"), "--emit-tests", str(emitted)],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"Python showcase verify failed:\n{proc.stdout}\n{proc.stderr}"
    assert "ROMI VERIFICATION CERTIFICATE [VERIFIED]" in proc.stdout
    assert "Entries       : 6 proven, 2 refuted, 0 open" in proc.stdout
    assert (emitted / "test_werkzeug_suffix_range_clamping.py").is_file()
    assert (emitted / "test_urllib3_dot_segments_trailing_slash.py").is_file()


def test_showcase_julia_verify(tmp_path: Path) -> None:
    emitted = tmp_path / "julia_tests"
    proc = subprocess.run(
        ["romi", "verify", "--dir", str(ROMI_ROOT / "showcase" / "julia"), "--emit-tests", str(emitted)],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"Julia showcase verify failed:\n{proc.stdout}\n{proc.stderr}"
    assert "ROMI VERIFICATION CERTIFICATE [VERIFIED]" in proc.stdout
    assert "Entries       : 1 proven, 1 refuted, 0 open" in proc.stdout
    assert (emitted / "test_julia_ranges_reverse_typemin.jl").is_file()


def test_tier1_emit_bytecode_roundtrip(tmp_path: Path) -> None:
    out_lean = tmp_path / "StdlibDemoCheck.lean"
    demo = ROMI_ROOT / "showcase" / "python-tier1" / "tier1_stdlib_demo.py"
    proc = subprocess.run(
        [
            "romi",
            "emit-bytecode",
            "--python",
            "/home/antigravity/.local/py315/bin/python3.15",
            "--namespace",
            "UserBytecode.StdlibDemoCheck",
            "-o",
            str(out_lean),
            f"{demo}::demo_tier1",
        ],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"emit-bytecode failed:\n{proc.stdout}\n{proc.stderr}"
    text = out_lean.read_text(encoding="utf-8")
    assert 'def bytecodeVersion : String := "3.15.2"' in text
    assert 'name := "demo_tier1"' in text
    assert "def program : Program" in text


def test_tier1_romipy_zero_escapes_and_29_areas() -> None:
    romipy_dir = ROMI_ROOT / "lean" / "romipy"
    tier1_lean_dir = ROMI_ROOT / "showcase" / "python-tier1" / "lean"
    assert scan_forbidden_tokens(romipy_dir) == []
    assert scan_forbidden_tokens(tier1_lean_dir) == []

    lawful_src = (romipy_dir / "RomiPy" / "LawfulExt.lean").read_text(encoding="utf-8")
    assert "theorem extOM_lawful" in lawful_src
    assert "theorem allWiredAreas_count : allWiredAreas.length = 29 := rfl" in lawful_src

    ext_src = (romipy_dir / "RomiPy" / "ExtOM.lean").read_text(encoding="utf-8")
    assert "def allWiredAreas : List String" in ext_src


def test_showcase_python_tier1_verify_and_emit_tests(tmp_path: Path) -> None:
    emitted = tmp_path / "tier1_repro_tests"
    proc = subprocess.run(
        ["romi", "verify", "--dir", str(ROMI_ROOT / "showcase" / "python-tier1"), "--emit-tests", str(emitted)],
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"Tier 1 verify failed:\n{proc.stdout}\n{proc.stderr}"
    assert "ROMI VERIFICATION CERTIFICATE [VERIFIED]" in proc.stdout
    assert "zero-test" in proc.stdout
    assert "REFINED" in proc.stdout
    assert "Entries       : 3 proven, 2 refuted, 0 open" in proc.stdout
    assert (emitted / "test_werkzeug_suffix_range_clamping.py").is_file()
    assert (emitted / "test_urllib3_dot_segments_trailing_slash.py").is_file()


def test_zero_test_mode_rejects_missing_refinement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import romi.verify as rv

    ws = tmp_path / "zt_ws"
    (ws / "lean").mkdir(parents=True)
    (ws / "bugs").mkdir(parents=True)
    (ws / "romi.toml").write_text(
        textwrap.dedent(
            f"""\
            schema_version = 1
            mode = "zero-test"
            require_refinement = true

            [pack]
            id = "python"
            display_name = "Python"
            path = "{PYLEAN_PACK}"
            """
        ),
        encoding="utf-8",
    )
    (ws / "lean" / "UserModels.lean").write_text(
        textwrap.dedent(
            """\
            def entries := [
              { id := "missing-ref-entry"
                sourceFile := "demo.py"
                targetFns := ["foo"]
                statement := "Foo obeys spec."
                status := .proven }
            ]
            """
        ),
        encoding="utf-8",
    )
    (ws / "review.tsv").write_text(
        "file\tline\tname\tentry\tverdict\tmirror\tproperty\tsettled\treason\n"
        "demo.py\t1\tfoo\tmissing-ref-entry\tFAITHFUL\tyes\tyes\tyes\tok\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(rv, "run_lean_audit", lambda _lean_dir: (True, "ROMI AUDIT: 1 properties: 1 proven"))
    res = rv.verify_workspace(ws)
    assert not res.ok
    assert res.zero_test
    assert any("missing-ref-entry" in e and "refinement" in e for e in res.errors)

