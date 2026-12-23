# ROMI Language Pack Specification (v1)

This specification defines how to structure any Lean 4 language formalization (`PyLean`, `JuliaLean`, `GoLean`, `RustLean`, `JsLean`, etc.) so **ROMI** can verify ordinary user code in that language with finished proofs, zero-hollow review, and fast laptop builds.

Run `romi pack check <path-to-pack>` to validate compliance.

---

## 1. Repository Layout & Module Hygiene

Large language formalizations can exceed 500,000 lines of Lean and 64 GB RAM to build monolithically. ROMI works on ordinary laptops **because consumers selectively import leaf model modules without loading full proof suites.**

```text
<pack-repo>/
  romi-pack.toml                    # Required: pack manifest (Section 2)
  romi-index.json                   # Required: symbol-to-Lean index (Section 3)
  language_pitfalls.md              # Required: 20-50 lines of language-specific rules
  adapters/
    gen_index.py                    # Recommended: regenerates romi-index.json
    extract.<ext>                   # Required: function & stdlib-call extractor
    diff_runner.<ext>               # Required: runtime side of JSONL difftest
    pack_cache.py                   # Required: Option C per-area .olean plan/pack/sync
    lower.<ext>                     # Optional: deterministic bytecode/IR frontend (Section 9)
  lean/
    lean-toolchain                  # Required: pinned Lean 4 version
    lakefile.toml                   # Required: defines <Lang>Lean library
    <Lang>Lean/
      Core.lean                     # Required: error monad & core language primitives
      DiffCore.lean                 # Required: JSONL helpers
      Registry.lean                 # Required: Registry Entry type
      <Area>/
        Model.lean                  # Leaf model definitions (or multiple leaf files)
        Lemmas.lean                 # Optional: small reusable lemmas for downstream proofs
        *Props.lean                 # Heavy theorems & proofs
        Diff.lean                   # Differential-test handler
      <Area>.lean                   # Area registry barrel
    <Lang>Lean.lean                 # Top-level barrel (NEVER imported by leaf models or user code)
    Audit.lean                      # Zero-escape registry auditor
    DiffMain.lean                   # JSONL differential-test binary
  coverage/
    methods/<file>.tsv              # Function inventory
    review/<file>.tsv               # Independent FAITHFUL / HOLLOW review verdicts
    REVIEW_PROMPT.md                # Review rubric
  bugs/<id>.yaml                    # Confirmed upstream bugs with reproducers
```

### Hard Acyclic Import Rules
1. **Model leaf modules** MUST ONLY import `<Lang>Lean.Core`, other model modules, and lightweight `Lemmas.lean` files.
2. **Model leaf modules** MUST NEVER import `*Props.lean`, `Refute*.lean`, `Diff.lean`, `Registry.lean`, `All.lean`, or the top-level `<Lang>Lean.lean` barrel.
3. **Reusable lemmas** intended for downstream user proofs SHOULD live in small `<Area>/Lemmas.lean` modules isolated from heavy proof suites.
4. **No Mathlib dependency** is strongly recommended for small `.olean` caches and <5s laptop builds.
5. Set a per-file elaboration memory cap in `lakefile.toml` (e.g. `moreLeanArgs = ["-M8000"]`).

---

## 2. Pack Manifest (`romi-pack.toml`)

```toml
schema_version = 1

[pack]
id = "python"                          # Lowercase id: "python", "julia", "go", ...
display_name = "CPython 3.15.2"
language_extensions = [".py"]
runtime_version = "3.15.2"
upstream_repo = "python/cpython"
upstream_commit = "<commit-or-tag>"

[lean]
package_name = "PyLean"
lean_dir = "lean"
toolchain_file = "lean/lean-toolchain"
core_module = "PyLean.Core"
diff_core_module = "PyLean.DiffCore"
registry_module = "PyLean.Registry"

[cache]
# Option C: per-area compressed tarballs + cache-manifest.json on GitHub Releases
# (swap URL templates for R2/S3 with zero ROMI Core changes).
mode = "per-area"
format = "zst"
manifest_url_template = "https://github.com/<owner>/<repo>/releases/download/cache-{git_sha}/cache-manifest.json"
area_url_template = "https://github.com/<owner>/<repo>/releases/download/cache-{git_sha}/{filename}"

[adapters]
gen_index = ["python3", "adapters/gen_index.py"]
extract = ["python3", "adapters/extract.py"]
diff_runner = ["python3", "adapters/diff_runner.py"]
pack_cache = ["python3", "adapters/pack_cache.py"]
repro_cmd = ["python3", "{script}"]    # Must print "REPRODUCED <id>" as final stdout line
# Optional Section 9 direct bytecode/IR frontend:
# lower = ["python3", "adapters/lower.py"]
# vm_module = "PyLean.Bytecode.Exec"

[prompts]
language_pitfalls = "language_pitfalls.md"
review_addendum = "coverage/REVIEW_PROMPT.md"
```

---

## 3. Machine-Readable Symbol Index (`romi-index.json`)

Auto-generated from `coverage/methods/*.tsv`, `coverage/review/*.tsv`, `bugs/*.yaml`, and the Lean import graph:

```json
{
  "schema_version": 1,
  "pack_id": "python",
  "runtime_version": "3.15.2",
  "upstream_commit": "<sha>",
  "pack_commit": "<sha>",
  "lean_toolchain": "leanprover/lean4:v4.35.0",
  "stats": {
    "total_indexed_symbols": 5042,
    "faithful_symbols": 4326,
    "areas_count": 29
  },
  "areas": {
    "Core": { "module_count": 3, "model_modules": ["PyLean.Core"], "deps": [], "has_difftest": false },
    "Ipaddress": { "module_count": 20, "model_modules": ["PyLean.Ipaddress.Model"], "deps": ["Core"], "has_difftest": true }
  },
  "symbols": {
    "ipaddress._BaseNetwork.overlaps": {
      "source_file": "Lib/ipaddress.py",
      "lines": [743, 748],
      "area": "Ipaddress",
      "lean_module": "PyLean.Ipaddress.Model",
      "lean_defs": ["Net", "overlapsOp"],
      "lemma_modules": ["PyLean.Ipaddress.Spec"],
      "required_areas": ["Core", "Ipaddress"],
      "import_hygiene": "clean",
      "review_status": "FAITHFUL",
      "diff_verified": true,
      "known_bugs": []
    }
  }
}
```

Rules:
- `review_status` MUST be `"FAITHFUL"` only after independent zero-hollow review.
- `required_areas` MUST be computed from the **module-level** cycle-safe transitive import closure of `lean_module`.
- Any confirmed upstream bug affecting the symbol MUST be listed in `known_bugs`.

---

## 4. Core Lean Modelling Conventions

1. **Explicit error monad:** Model exceptions/errors as `Except LangErr α` with exact class name and message (`~` prefix only when dynamic formatted values are interpolated).
2. **Exact machine semantics:** Model wraparound/overflow explicitly for fixed-width integers; use exact bit-level `Binary64`/`Binary32` for IEEE-754 floats (never Lean's opaque `Float`).
3. **Explicit loop fuel:** Return a dedicated `.modelFuel` error on exhaustion; never treat `.modelFuel` as a real target outcome.
4. **Fallible, re-entrant callbacks:** Where the target language allows user hooks (`__eq__`, `__index__`, custom iterators/comparators), model them as fallible `Except`-returning functions that can raise or mutate state.
5. **Line-by-line mirroring:** Follow exact branch order, validation order, fast/slow paths, and cite `<file>:<start>-<end>`.
6. **Separate twins:** Model C fast paths and pure-language fallbacks separately and prove explicit agreement properties.

---

## 5. Zero-Escape Audit Contract

- Allowed axioms: `[propext, Classical.choice, Quot.sound]` only.
- Forbidden tokens anywhere in model/proof files: `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `@[extern]`, `implemented_by`, and custom `axiom`.
- Every settled entry must have exact theorem type `prop` (`proven`) or `¬ prop` (`refuted`, with non-empty `bug` id).
- Every registered `prop` must quantify over inputs (worked-example statements rejected).

---

## 6. Differential Testing Wire Protocol (JSON Lines)

- **Request (stdin):** `{"mod": "<area>", "fn": "<name>", ...args}`
- **Response (stdout):**
  - `{"ok": <json_value>}`
  - `{"exc": "<ClassName>", "msg": "<message>"}` (if Lean's `msg` starts with `"~"`, match on `exc` only)
  - `{"internal_error": "<reason>"}` (always fails the difftest)
- Hand-mirrored models MUST reach **100% agreement on ≥50,000 edge-heavy cases across ≥3 seeds**.

---

## 7. Reproducer & Bug Record Contract

Every `refuted` entry MUST have `bugs/<id>.yaml` and a standalone reproducer script executable via `adapters.repro_cmd` whose **exact final stdout line** is:

```text
REPRODUCED <id>
```

---

## 8. Option C Per-Area `.olean` Cache Contract

1. Partition `.lake/build/lib/lean/<Lang>Lean/` into `Core` plus one archive per `<Area>` (`area-Core.tar.zst`, `area-<Area>.tar.zst`) containing `.olean` and `.ilean` files relative to `lib/lean/`.
2. Emit `cache-manifest.json` (+ `.sha256`) recording `filename`, `sha256`, `size_bytes`, `module_count`, and cycle-safe transitive `deps` per area.
3. Publish to GitHub Releases (`cache-<short-sha>`).
4. `adapters/pack_cache.py sync` resolves the cycle-safe transitive closure (always including `Core`), fetches only needed tarballs, **strictly verifies SHA-256 before extraction**, rejects symlinks/path traversal, and extracts into the consumer's `.lake/build/lib/lean/`.

---

## 9. Optional Direct Bytecode / IR Frontend

Packs that model their runtime's VM/IR (e.g., `PyLean.Bytecode`) MAY define `[adapters].lower` and `[adapters].vm_module`. When a user function lowers deterministically and all opcodes/callees are covered by the validated VM and `FAITHFUL` stdlib models, per-function difftesting can be skipped because proofs target the compiled bytecode directly.

---

## 10. Compliance Checklist (`romi pack check`)

- [ ] `romi-pack.toml` valid against schema v1
- [ ] `romi-index.json` valid; all `lean_module` files exist and `required_areas` are valid
- [ ] `adapters/pack_cache.py plan` passes with zero top-level barrel violations
- [ ] `adapters/extract` and `adapters/diff_runner` present and conform to the JSONL / JSON schemas
- [ ] `language_pitfalls.md` present
- [ ] `Audit.lean` passes with zero escapes and standard axioms only
