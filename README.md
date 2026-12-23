# ROMI

**ROMI** is a language-agnostic, Lean 4–backed formal verifier for **ordinary source code** in any language formalized the way [`python-formalization`](https://github.com/Broyojo/python-formalization) (`PyLean`) and [`julia-in-lean`](https://github.com/MilesCranmer/julia-in-lean) (`JuliaLean`) are structured.

Instead of asking developers to rewrite code in a new dependently typed language, ROMI lets you verify existing functions on top of precompiled, selectively imported Lean 4 models of your language's standard library and runtime—enforcing **finished proofs (zero escapes)**, **independent zero-hollow review**, and **real runtime reproducers** for every refutation.

---

## Core Guarantees

1. **Zero-escape Lean 4 proofs (`romi audit`):** Every settled theorem must state its exact registered `Prop` (or `¬ Prop`), depend only on `[propext, Classical.choice, Quot.sound]`, quantify over inputs (worked examples rejected), and contain zero `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `@[extern]`, `implemented_by`, or custom axioms.
2. **Zero-hollow independent review (`REVIEW_PROMPT.md`):** A separate fresh-context reviewer verifies `MIRROR`, `PROPERTY` (including the broken-stub test: would `fun _ => .error` pass?), and `SETTLED` before any row earns a `FAITHFUL` verdict in `review.tsv`.
3. **Real runtime reproducers (`romi verify`):** Every refutation must execute a standalone script on the real target runtime whose final stdout line is `REPRODUCED <id>`. `romi verify --emit-tests <dir>` turns confirmed refutations into runnable regression tests (`pytest` / Julia).
4. **Fast laptop builds on top of huge language formalizations:** ROMI selectively imports leaf model modules (plus Option C per-area `.olean` caches), compiling user proofs on top of `PyLean`'s 652k-line CPython 3.15.2 semantics in **~2–6 seconds** and **<1 GB RAM**.
5. **One prover across languages:** The exact same `romi` CLI, `Romi.Registry`, `Romi.Audit`, `Romi.DiffCore`, and `REVIEW_PROMPT.md` work unchanged on both Python (`PyLean`) and Julia (`JuliaLean`)—and any new language following [`LANGUAGE_PACK_SPEC.md`](LANGUAGE_PACK_SPEC.md).

---

## Quickstart

```sh
# 1. Install the stdlib-only ROMI CLI
pip install -e .

# 2. Validate a Language Pack against the ROMI spec
romi pack check ../python-formalization
romi pack check packs/julia

# 3. Initialize a verification workspace for your project
romi init --pack ../python-formalization --dir .romi

# 4. Extract a function and discover which PyLean leaf models it uses
romi extract --pack ../python-formalization path/to/app.py::my_func --human

# 5. Run the zero-escape Lean audit + reproducer + FAITHFUL review gate
romi verify --dir showcase/python --emit-tests /tmp/romi_repros
romi verify --dir showcase/julia
```

---

## Showcase Results (Python + Julia)

All showcase models were verified with **150,000-case (50,000 × 3 seeds) differential tests** against the real installed runtimes, **finished Lean 4.35.0 proofs** passing `romi audit`, and **3-pass independent fresh-context zero-hollow review** (**10/10 `FAITHFUL`**):

| Language & Package | Target Function | Result |
|---|---|---|
| Python · `werkzeug` | `Range.range_for_length` (`datastructures/range.py:69-83`, `http.py:1486-1501`) | **Refuted** RFC 9110 §14.1.2 suffix clamping (`bytes=-500` on len 100 → `None`) → **Patched (`max(0, start + length)`) → Flipped to PROVEN** (+ exact bounds & explicit-range spec proven) |
| Python · `urllib3` | `_remove_path_dot_segments` (`util/url.py:323-350`) | **Refuted** RFC 3986 §5.2.4 conformance (`"a/.."` → `""` vs `"/"`; missed by 50,000 generic Hypothesis `st.text()` calls) → **Patched → Exact equivalence to literal RFC 3986 §5.2.4 PROVEN** for all paths (+ plain & middle-dot normalization proven) |
| Python · `packaging` | `_cmpkey` (`version.py:1194-1269`) | **PROVEN** PEP 440 trailing-zero invariance, non-zero tail preservation & strict stage ordering (`dev < a < b < rc < stable < post`) for all inputs |
| Julia 1.11.9 · `Base` | `_reverse(::StepRange)` (`base/range.jl:1382`, `334-384`) | **Refuted** `Int8(0):Int8(-128):Int8(-128)` (`length 2 → 0`) → **Patched (non-wrapping step negation) → Flipped to PROVEN** (`start=stop`, `step=-step`, exact element count for all `IntTy`) |

See [`showcase/BENCHMARK.md`](showcase/BENCHMARK.md) for the full differential test, zero-hollow review, and Hypothesis comparison numbers.

---

## Tier 1: Zero-Test CPython 3.15.2 Bytecode Refinement

`showcase/python-tier1/` removes per-function differential tests completely (`mode = "zero-test"`, `require_refinement = true`): every entry carries a Lean 4 **refinement theorem** (`refinement := some \`...`) proving its mirrored model agrees with the **mechanically emitted CPython 3.15.2 bytecode** (`romi emit-bytecode`) executed by `PyLean.Bytecode.evalFrame` / `RomiPy.evalFunc` under `RomiPy.extOM` (lawful via `RomiPy.extOM_lawful`, all 29 `PyLean` areas wired in `allWiredAreas`):

- **`werkzeug-range-exact-spec`** (`PROVEN | REFINED | FAITHFUL`) — bounds soundness & explicit-range completeness for `Range.range_for_length` + `is_byte_range_valid` (92 + 137 CPython 3.15.2 bytecode slots, nested `CALL 3`).
- **`werkzeug-suffix-range-satisfiable`** (`REFUTED | REFINED | REPRODUCED | FAITHFUL`) — RFC 9110 §14.1.2 suffix clamping bug reproduced on CPython 3.15.2.
- **`urllib3-matches-rfc3986`** (`REFUTED | REFINED | REPRODUCED | FAITHFUL`) — RFC 3986 §5.2.4 trailing-slash bug on `"a/.."` (213 bytecode slots), reproduced on CPython 3.15.2.
- **`urllib3-normalizes-plain-and-middle-dots`** (`PROVEN | REFINED | FAITHFUL`) — plain-path preservation & middle `/./` / `/mid/../` cancellation directly over bytecode-refined `removePathDotSegmentsStr`.
- **`tier1-stdlib-demo-spec`** (`PROVEN | REFINED | FAITHFUL`) — `IMPORT_NAME math`, `math.gcd`, `bytearray()`/`.append(g % 256)`/`len(buf)`, `str %`, and CPython 3.15.2's 4300-digit `int_max_str_digits` `ValueError` guard (77 bytecode slots, both `.ok` and `.error` unwind/`tracebackHere` paths refined; Pass 1 independent zero-hollow review caught the missing 4300-digit limit in `RomiPy.Gaps.formatConv`, fixed in `Gaps.lean` and re-verified `FAITHFUL` in Pass 2).

```sh
# Emit CPython 3.15.2 bytecode as a Lean 4 module
romi emit-bytecode --python /path/to/python3.15 --namespace UserBytecode.MyApp -o MyAppBytecode.lean app.py::my_func

# Verify the zero-test bytecode refinement showcase (0 per-function difftests)
romi verify --dir showcase/python-tier1 --emit-tests /tmp/romi_tier1_repros
```

---

## Repository Layout

```text
lean/Romi/                  Language-agnostic Lean 4 library (Registry, Audit, DiffCore)
lean/romipy/                RomiPy: all 29 PyLean areas wired, lawful extOM, Gaps (incl. 4300-digit %d guard)
romi/                       Stdlib-only Python CLI (init, pack, extract, emit-bytecode, diff, audit, verify, repin)
romi/prompts/               Universal SKILL.md and REVIEW_PROMPT.md rubrics
packs/julia/                Official JuliaLean Language Pack adapter
showcase/python/            Verified werkzeug, urllib3, and packaging showcase (built on PyLean)
showcase/python-tier1/      Zero-test CPython 3.15.2 bytecode refinement showcase (5/5 REFINED + FAITHFUL)
showcase/julia/             Verified Julia Base.StepRange showcase (built on JuliaLean)
LANGUAGE_PACK_SPEC.md       Agent-ready specification for adding new formalized languages
tests/test_romi.py          End-to-end pytest suite
```

---

## Adding a New Formalized Language

To connect any Lean 4 language formalization (`GoLean`, `RustLean`, `JsLean`, etc.) to ROMI, follow [`LANGUAGE_PACK_SPEC.md`](LANGUAGE_PACK_SPEC.md) and validate with `romi pack check <path>`.

---

## License

Apache-2.0.
