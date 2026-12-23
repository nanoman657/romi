# ROMI Prover Playbook

Follow these four steps strictly for every target function you verify with ROMI.

## 1. Extract & Mirror
- Run `romi extract --pack <pack> <file>::<fn>` to inspect the exact source span, docstring, local helpers, and pre-existing Language Pack models (`recommended_imports`).
- Import **only** the specific leaf model modules needed (never the top-level `<Lang>Lean` barrel).
- Mirror the function body line-by-line in Lean under `lean/UserModels/`: same branch order, same check order, same error/exception types and messages, same integer/float semantics, and explicit line citations (`<file>:<start>-<end>`).
- Model loops with explicit `fuel : Nat`; fuel exhaustion is never a valid target-language outcome.

## 2. Differential Test (Before Proving)
- Write an edge-heavy case generator covering `0`, `±1`, every branch boundary, type min/max, empty collections, malformed inputs, and special floats.
- Run `romi diff` until **100% agreement on ≥50,000 cases across ≥3 seeds**.
- A mismatch between the model and the real runtime is a **model bug** until proven otherwise. Fix the model before stating properties.

## 3. State Properties & Finish Proofs (or Refute)
- Quantify every property over **all** valid inputs. Every hypothesis must be a documented precondition or a type invariant—never assume away overflow, bounds, or edge inputs.
- Never weaken a false property to get a proof:
  - **Proven:** finish a full Lean 4 proof `thm : prop` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Forbidden: `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `@[extern]`, `implemented_by`, custom axioms.
  - **Refuted:** prove `thm : ¬ prop`, create `bugs/<bug-id>.yaml` and a standalone runtime reproducer printing `REPRODUCED <bug-id>` as its final stdout line on the real runtime.
  - **Refute → Fix → Flip:** after fixing the bug in target code, update the Lean mirror to match the fixed code and flip the **exact same theorem** from `refuted` to `proven`.
- Run `romi audit` and confirm zero failures.

## 4. Independent Zero-Hollow Review
- Hand off to a **separate reviewing agent in a fresh context** running `REVIEW_PROMPT.md`.
- Only entries marked `FAITHFUL` in `review.tsv` count as verified by `romi verify`.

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
