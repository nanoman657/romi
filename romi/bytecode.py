"""Mechanical CPython 3.15.2 bytecode -> Lean `PyLean.Bytecode.Code` emitter (`romi emit-bytecode`)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

DEFAULT_PYLEAN_ROOT = Path(__file__).resolve().parent.parent.parent / "python-formalization"

# Inline dumper executed under the target CPython 3.15.2 binary.
_DUMPER_SCRIPT = r'''
import json, struct, sys, types

path = sys.argv[1]
qualnames = [q for q in sys.argv[2].split(",") if q]

def enc_const(c, table):
    if c is None:
        return ["n"]
    if c is Ellipsis:
        return ["e"]
    if c is True:
        return ["t"]
    if c is False:
        return ["F"]
    if isinstance(c, int):
        return ["i", str(c)]
    if isinstance(c, float):
        return ["f", str(struct.unpack("<Q", struct.pack("<d", c))[0])]
    if isinstance(c, str):
        return ["s", c]
    if isinstance(c, bytes):
        return ["b", list(c)]
    if isinstance(c, tuple):
        return ["T", [enc_const(x, table) for x in c]]
    if isinstance(c, frozenset):
        return ["Z", [enc_const(x, table) for x in c]]
    if isinstance(c, slice):
        return ["S", [enc_const(c.start, table), enc_const(c.stop, table), enc_const(c.step, table)]]
    if isinstance(c, types.CodeType):
        return ["c", dump(c, table)]
    return ["n"]

def dump(co, table):
    idx = len(table)
    table.append(None)
    names = []
    n = 0
    while True:
        try:
            names.append(co._varname_from_oparg(n))
            n += 1
        except (IndexError, ValueError):
            break
    # Also fetch co_localspluskinds if exposed in 3.15
    kinds = list(getattr(co, "_co_localspluskinds", ()))
    table[idx] = {
        "name": co.co_name,
        "qualname": co.co_qualname,
        "flags": co.co_flags,
        "argcount": co.co_argcount,
        "posonly": co.co_posonlyargcount,
        "kwonly": co.co_kwonlyargcount,
        "nlocalsplus": n,
        "ncellvars": len(co.co_cellvars),
        "nfreevars": len(co.co_freevars),
        "stacksize": co.co_stacksize,
        "consts": [enc_const(c, table) for c in co.co_consts],
        "names": list(co.co_names),
        "localsplus": names,
        "localspluskinds": kinds,
        "code": list(co.co_code),
        "exctable": list(co.co_exceptiontable),
        "index": idx,
    }
    return idx

def collect_codes(co, out):
    out.append(co)
    for c in co.co_consts:
        if isinstance(c, types.CodeType):
            collect_codes(c, out)

src = open(path, encoding="utf-8").read()
mod_co = compile(src, path, "exec")
all_codes = []
collect_codes(mod_co, all_codes)

table = []
roots = {}
if not qualnames or qualnames == ["<module>"]:
    roots["<module>"] = dump(mod_co, table)
else:
    by_qual = {}
    for c in all_codes:
        by_qual.setdefault(c.co_qualname, c)
        by_qual.setdefault(c.co_name, c)
    for q in qualnames:
        if q not in by_qual:
            avail = sorted(set(c.co_qualname for c in all_codes))[:40]
            sys.stderr.write(f"qualname {q!r} not found in {path}; sample={avail}\n")
            sys.exit(2)
        roots[q] = dump(by_qual[q], table)

payload = {
    "python_version": ".".join(str(x) for x in sys.version_info[:3]),
    "source_file": path,
    "roots": roots,
    "codes": table,
}
print(json.dumps(payload))
'''


def find_py315(explicit: str | None = None, allow_mismatch: bool = False) -> str:
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    env_py = os.environ.get("ROMI_PY315")
    if env_py:
        candidates.append(env_py)
    local_py = Path.home() / ".local" / "py315" / "bin" / "python3.15"
    candidates.append(str(local_py))
    for name in ("python3.15", "python3"):
        found = shutil.which(name)
        if found:
            candidates.append(found)

    checked: list[str] = []
    for cand in candidates:
        p = Path(cand)
        if not (p.is_file() and os.access(p, os.X_OK)):
            continue
        proc = subprocess.run(
            [cand, "-c", "import sys; print('.'.join(map(str, sys.version_info[:3])))"],
            capture_output=True,
            text=True,
        )
        ver = proc.stdout.strip()
        checked.append(f"{cand} ({ver})")
        if ver.startswith("3.15.") or allow_mismatch:
            return cand
    raise RuntimeError(
        "CPython 3.15.x not found (required to match PyLean.Bytecode.Opcode 1:1). "
        f"Checked: {checked}. Pass --python /path/to/python3.15 or set ROMI_PY315."
    )


def load_opcode_table(pylean_root: Path = DEFAULT_PYLEAN_ROOT) -> dict[int, str]:
    opcode_file = pylean_root / "lean" / "PyLean" / "Bytecode" / "Opcode.lean"
    text = opcode_file.read_text(encoding="utf-8")
    m = re.search(r"def Op\.toNat\s*:\s*Op\s*→\s*Nat\s*(.*?)(?=\n\n|\n/--|\ndef )", text, re.S)
    if not m:
        raise RuntimeError(f"Could not parse Op.toNat from {opcode_file}")
    by_num: dict[int, str] = {}
    for name, num_s in re.findall(r"\|\s*\.([A-Z0-9_]+)\s*=>\s*(\d+)", m.group(1)):
        by_num[int(num_s)] = name
    return by_num


def lean_str(s: str) -> str:
    esc = (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    out = []
    for ch in esc:
        cp = ord(ch)
        if cp < 0x20:
            out.append(f"\\x{cp:02x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_ident(name: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9_]", "_", name.replace("<", "").replace(">", ""))
    clean = re.sub(r"_+", "_", clean).strip("_")
    return clean or "anon"


def encode_const_lean(c: list[Any], code_offset: int = 2) -> str:
    tag = c[0]
    if tag == "n":
        return ".none"
    if tag == "e":
        return ".ellipsis"
    if tag == "t":
        return ".bool true"
    if tag == "F":
        return ".bool false"
    if tag == "i":
        v = int(c[1])
        return f".int ({v})" if v < 0 else f".int {v}"
    if tag == "f":
        return f".float ({int(c[1])} : UInt64)"
    if tag == "s":
        return f".str {lean_str(c[1])}"
    if tag == "b":
        bs = ", ".join(str(b) for b in c[1])
        return f".bytes [{bs}]"
    if tag == "c":
        return f".code {int(c[1]) + code_offset}"
    # Complex heap constants (tuple, slice, frozenset) are represented cleanly as `.none`
    # in the static literal array and materialized separately via `loadConstTuple` helpers if present.
    return ".none"


def const_needs_heap(c: list[Any]) -> bool:
    return c[0] in ("T", "Z", "S")


def dump_bytecode_json(
    source_file: Path,
    qualnames: list[str],
    python: str | None = None,
    allow_mismatch: bool = False,
) -> dict[str, Any]:
    py = find_py315(python, allow_mismatch=allow_mismatch)
    proc = subprocess.run(
        [py, "-c", _DUMPER_SCRIPT, str(source_file.resolve()), ",".join(qualnames)],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Bytecode extraction failed ({py}):\n{proc.stderr.strip()}")
    return json.loads(proc.stdout)


def bytecode_sha256(payload: dict[str, Any]) -> str:
    canon = json.dumps(payload["codes"], sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]


def render_const_builder_lean(c: list[Any], code_offset: int = 2) -> str:
    tag = c[0]
    if tag == "T":
        elems = ", ".join(render_const_builder_lean(x, code_offset) for x in c[1])
        return f"(← mkTuple (← ([{elems}] : List (RM Val)).mapM id))"
    if tag == "S":
        a, b, s = (render_const_builder_lean(x, code_offset) for x in c[1])
        return f"(← alloc (.slice {a} {b} {s}))"
    if tag == "Z":
        elems = ", ".join(render_const_builder_lean(x, code_offset) for x in c[1])
        return f"(← mkFrozenSet (← ([{elems}] : List (RM Val)).mapM id))"
    return f"pure ({encode_const_lean(c, code_offset)})"


def emit_lean_bytecode(
    payload: dict[str, Any],
    namespace: str,
    opcode_table: dict[int, str],
    code_offset: int = 2,
    use_romipy: bool = True,
) -> str:
    codes: list[dict[str, Any]] = payload["codes"]
    sha = bytecode_sha256(payload)
    ver = payload["python_version"]
    src = payload["source_file"]

    lines: list[str] = [
        "import PyLean.Bytecode.Exec",
    ]
    if use_romipy:
        lines.append("import RomiPy.Codec")
    lines += [
        "",
        "/-!",
        f"Mechanically extracted CPython {ver} bytecode from `{src}`.",
        f"Bytecode SHA-256 (short): `{sha}`",
        "Generated by `romi emit-bytecode` — DO NOT EDIT BY HAND.",
        "-/",
        "",
        f"namespace {namespace}",
        "",
        "open PyLean.Bytecode",
        "",
        f'def bytecodeVersion : String := {lean_str(ver)}',
        f'def bytecodeHash : String := {lean_str(sha)}',
        "",
    ]

    # Check if any code object has tuple/frozenset/slice constants
    has_heap_consts = any(any(const_needs_heap(c) for c in co["consts"]) for co in codes)

    for co in codes:
        idx = co["index"]
        raw = co["code"]
        instrs: list[str] = []
        i = 0
        while i + 1 < len(raw):
            opnum = raw[i]
            arg = raw[i + 1]
            opname = opcode_table.get(opnum)
            if opname is None:
                raise RuntimeError(f"Unknown CPython {ver} opcode {opnum} in {co['qualname']} at offset {i}")
            instrs.append(f"{{ op := .{opname}, arg := {arg} }}")
            i += 2

        consts_s = ", ".join(encode_const_lean(c, code_offset) for c in co["consts"])
        names_s = ", ".join(lean_str(n) for n in co["names"])
        locals_s = ", ".join(lean_str(n) for n in co["localsplus"])
        kinds_s = ", ".join(str(k) for k in co.get("localspluskinds", []))
        exct_s = ", ".join(str(x) for x in co["exctable"])
        instrs_s = ",\n    ".join(instrs)

        lines += [
            f"def code_{idx} : Code := {{",
            f"  name := {lean_str(co['name'])}",
            f"  qualname := {lean_str(co['qualname'])}",
            f"  flags := {co['flags']}",
            f"  argcount := {co['argcount']}",
            f"  posonlyargcount := {co['posonly']}",
            f"  kwonlyargcount := {co['kwonly']}",
            f"  nlocalsplus := {co['nlocalsplus']}",
            f"  ncellvars := {co['ncellvars']}",
            f"  nfreevars := {co['nfreevars']}",
            f"  stacksize := {co['stacksize']}",
            f"  consts := #[{consts_s}]",
            f"  names := #[{names_s}]",
            f"  localsplusnames := #[{locals_s}]",
            f"  localspluskinds := #[{kinds_s}]",
            f"  instrs := #[\n    {instrs_s}\n  ]",
            f"  exceptiontable := #[{exct_s}]",
            f"  version := {idx + 1}",
            "}",
            "",
        ]

    # Provide named aliases for each requested root
    for qname, ridx in payload["roots"].items():
        ident = lean_ident(qname)
        lines.append(f"abbrev codeIdx_{ident} : Nat := {ridx + code_offset}")
        lines.append(f"abbrev code_{ident} : Code := code_{ridx}")
    lines.append("")

    # Build program array with trampolineCode at 0 and initCleanupCode at 1
    code_refs = ", ".join(f"code_{co['index']}" for co in codes)
    if use_romipy:
        lines.append(f"def program : Program := #[RomiPy.trampolineCode, RomiPy.initCleanupCode, {code_refs}]")
    else:
        lines += [
            "def trampolineCode : Code :=",
            '  { name := "<trampoline>", instrs := #[',
            "      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },",
            "      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },",
            "      { op := .RESUME, arg := 8 }, { op := .CACHE, arg := 0 }] }",
            "def initCleanupCode : Code :=",
            '  { name := "__init__", flags := coOptimized, stacksize := 2, instrs := #[',
            "      { op := .EXIT_INIT_CHECK, arg := 0 }, { op := .RETURN_VALUE, arg := 0 },",
            "      { op := .RESUME, arg := 0 }, { op := .CACHE, arg := 0 }] }",
            f"def program : Program := #[trampolineCode, initCleanupCode, {code_refs}]",
        ]

    if has_heap_consts:
        lines += [
            "",
            "/-- Allocate heap constants (tuples, slices, frozensets) on `Rt.heap` and patch `program`. -/",
            "def loadProgram : RM Program := do",
            "  let mut p := program",
        ]
        for co in codes:
            idx = co["index"]
            pidx = idx + code_offset
            hcs = [(ci, c) for ci, c in enumerate(co["consts"]) if const_needs_heap(c)]
            if not hcs:
                continue
            lines.append(f"  let mut cs_{idx} := code_{idx}.consts")
            for ci, c in hcs:
                expr = render_const_builder_lean(c, code_offset)
                if expr.startswith("(← ") and expr.endswith(")"):
                    expr = expr[3:-1]
                lines.append(f"  let c_{idx}_{ci} ← ({expr} : RM Val)")
                lines.append(f"  cs_{idx} := cs_{idx}.setIfInBounds {ci} c_{idx}_{ci}")
            lines.append(f"  p := p.setIfInBounds {pidx} {{ code_{idx} with consts := cs_{idx} }}")
        lines.append("  pure p")
    else:
        lines += [
            "",
            "/-- No heap constants needed; returns `program` unchanged. -/",
            "def loadProgram : RM Program := pure program",
        ]

    lines += ["", f"end {namespace}", ""]
    return "\n".join(lines)


def emit_bytecode_file(
    target: str,
    output_path: Path,
    namespace: str | None = None,
    pylean_root: Path = DEFAULT_PYLEAN_ROOT,
    python: str | None = None,
    allow_mismatch: bool = False,
) -> dict[str, Any]:
    if "::" in target:
        file_part, q_part = target.split("::", 1)
        qualnames = [q.strip() for q in q_part.split(",") if q.strip()]
    else:
        file_part, qualnames = target, ["<module>"]
    src = Path(file_part).resolve()
    payload = dump_bytecode_json(src, qualnames, python=python, allow_mismatch=allow_mismatch)
    op_table = load_opcode_table(pylean_root)
    ns = namespace or f"UserBytecode.{lean_ident(src.stem).capitalize()}"
    lean_code = emit_lean_bytecode(payload, namespace=ns, opcode_table=op_table)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(lean_code, encoding="utf-8")
    return {
        "output": str(output_path),
        "namespace": ns,
        "python_version": payload["python_version"],
        "sha256": bytecode_sha256(payload),
        "codes": len(payload["codes"]),
        "roots": payload["roots"],
    }
