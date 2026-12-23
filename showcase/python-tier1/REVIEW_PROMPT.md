# ROMI Zero-Hollow Independent Review Rubric

You are an **independent reviewer** operating in a fresh context. Do **not** trust the author's summary. Read the real target source file and the Lean model/proof files directly.

For every settled (`proven` or `refuted`) entry in the workspace registry, inspect:
- The target source lines cited by the entry,
- The registry `Entry`, its `prop` definition, and **every** Lean definition it unfolds (including imported helpers),
- For `refuted` entries, the real runtime reproducer under `bugs/`.

Answer three strict questions:

1. **MIRROR (`yes`/`no`):** Does `prop` unfold a Lean function that faithfully mirrors *this* target function's body (branches, checks, order of evaluation, failure paths, loops, arithmetic, calls, and line citations)—rather than a hand-written spec, a different function, a bare result variable, or a `bind_ok`-style shortcut that discards the mirror?
2. **PROPERTY (`yes`/`no`):** Does `prop` state a meaningful, quantified promise from the docstring, docs, or an indisputable invariant, with hypotheses restricted to documented preconditions or type invariants?
   - **Broken-stub test:** Ask whether a broken implementation (such as `fun _ => .error ...`, returning a hard-coded constant, or ignoring a branch/input) would also satisfy the theorem. If **yes**, answer **`no`**.
   - **Real-runtime smoke test:** Confirm the exact quantified statement is actually true about the real runtime (not an artifact of an unmodelled corner).
3. **SETTLED (`yes`/`no`):** Does the entry pass `romi audit` (`proven` with exact type `prop` and standard axioms only; or `refuted` with `¬ prop` and a passing reproducer printing `REPRODUCED <id>` as its final line)?

## Verdict
- Mark **`FAITHFUL`** **only** if all three answers are `yes`.
- Otherwise mark **`HOLLOW`** and write a crisp one-sentence reason naming exactly what is missing or broken.
- When unsure, mark **`HOLLOW`**.

Append one tab-separated row per entry to `review.tsv`:
`file	line	name	entry	verdict	mirror	property	settled	reason`

---

## Language Pack Addendum (CPython 3.15.2)

# Python / CPython 3.15.2 Pitfalls (ROMI Prover & Reviewer Addendum)

Apply these checks alongside `coverage/REVIEW_PROMPT.md` whenever mirroring, proving, or reviewing Python code against `PyLean` (CPython 3.15.2).

## 1. Failure Paths, Callbacks, and Re-Entrancy
- Mirror every failure path, not just the success path: raising `__eq__`, `__hash__`, `__index__`, `__lt__`, `__buffer__`, `__release_buffer__`, or custom iterators.
- Model user callbacks and iterators as fallible `Py`-valued functions that can raise, mutate containers, or re-enter. A model over plain Lean `List`s cannot capture mutation-during-iteration or re-entrancy crashes.
- Preserve exact branch order, validation order, and re-checks performed after calling back into Python code.

## 2. C vs. Pure-Python Twins
- Never merge a C fast path and a pure-Python fallback (e.g., `_datetime` vs. `datetime.py`, `_bisect` vs. `bisect.py`, `_json` vs. `json.decoder`) into one model.
- C implementations often perform exact type checks (`PyLong_CheckExact`) where Python duck-types, or wrap integers (`Py_ssize_t`, `size_t`) where Python uses arbitrary precision.

## 3. Numeric & Representation Traps
- **Python `int`:** arbitrary precision (`Int`/`Nat` in Lean). In C code, explicitly model `Py_ssize_t` (`ssizeMin`..`ssizeMax`), unsigned wraparound, and `OverflowError`.
- **4300-digit limit:** converting huge `int` values to/from decimal `str` (including `%r` formatting in exception messages!) raises `ValueError` past 4,300 digits (`Objects/longobject.c`).
- **IEEE-754 floats:** NEVER use Lean's opaque `Float`. Always use `PyLean.Binary64.Model` (`F64`). Remember non-int inputs (e.g., `float`, `Decimal`, `Fraction`, `bool` subclassing `int`).
- **Strings / bytes:** preserve exact exception classes and messages; prefix with `~` only when formatted runtime objects are embedded.

## 4. Object Identity, Return Types, and Limits
- Do not force `Bool` where Python returns an arbitrary operand (e.g., `and`/`or`, fallback branches).
- Do not equate value structures (`=`) to claim Python object identity (`is`).
- Model C-stack recursion guards (`RecursionError`) where deep nesting triggers `Py_EnterRecursiveCall` / C-stack checks, and ensure loop fuel exhaustion (`PyExc.modelFuel`) is never treated as a valid Python outcome.
- Scope limits (state explicitly, never hide): metaclass overrides of `__eq__`/`__hash__`/`__repr__`, GC traversal (`tp_traverse`), and pure refcount drops in `tp_clear`/`tp_dealloc` are out of scope.

## 5. Anti-Hollow & Fidelity Gates
- **Broken-stub test:** ask whether `fun _ => .error ...`, returning a constant, or always picking the first branch would still satisfy the theorem. If yes, mark `HOLLOW`.
- Do not discard the mirrored call through a `bind_ok`-style step, rely on `rfl` over a one-line restatement, or register a concrete worked example as a property.
- Generic functions quantify over an abstract element type with explicit hypotheses (e.g., strict weak order for `__lt__`), never just `int`.
- Smoke-test every property statement directly on CPython 3.15.2 before relying on it: a formally valid proof about a mis-modelled corner is still false about Python.
- For refutations, require a standalone Python reproducer printing `REPRODUCED <id>` as its final line on CPython 3.15.2.

---

## Tier 1 Zero-Test Bytecode Refinement Addendum

Because `showcase/python-tier1` runs with `mode = "zero-test"` and `require_refinement = true` (zero per-function difftests, zero hybrid mode), also verify for every entry:

1. **REFINEMENT (`yes`/`no`):** Does the entry's `refinement := some \`...` theorem execute the mechanically emitted CPython 3.15.2 bytecode (`UserBytecode.*`) via `RomiPy.evalFunc` / `PyLean.Bytecode.evalFrame` under `RomiPy.extOM`, proving exact agreement with the exact Lean function unfolded by `prop` over ALL quantified inputs (not a subset, not a different helper, not discarding the bytecode call)?
2. **BYTECODE FIDELITY (`yes`/`no`):** Do `UserBytecode/*.lean` match the real CPython 3.15.2 bytecode emitted from the cited target Python files (via `romi emit-bytecode`)?
3. **OBJECT-MODEL LAWFULNESS (`yes`/`no`):** Does `RomiPy.extOM` satisfy `RomiPy.extOM_lawful`, and do `lean/romipy/` and `showcase/python-tier1/lean/` contain zero forbidden tokens (`sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `@[extern]`, `implemented_by`, custom axioms)?
4. **BUG REPRODUCERS (`yes`/`no`):** For every `refuted` entry, does its reproducer in `bugs/` run on CPython 3.15.2 (`/home/antigravity/.local/py315/bin/python3.15`) and print `REPRODUCED <id>` as its final line?

In the TSV reason, explicitly note refinement linkage (`refinement <-> prop`), bytecode version (`3.15.2`), and reproducer status when applicable.

