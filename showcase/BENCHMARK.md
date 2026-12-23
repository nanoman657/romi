# ROMI Showcase & Hypothesis Comparison

This benchmark compares **ROMI** (finished Lean 4 proofs + independent zero-hollow review + 150,000-case differential testing) against **Hypothesis** (property-based random testing) on real functions from installed PyPI packages (`werkzeug`, `urllib3`, `packaging`) and Julia 1.11 (`Base.StepRange`).

Reproduce the Hypothesis measurements locally:
```sh
python3 showcase/benchmark_hypothesis.py
```

---

## 1. Real Bugs Refuted, Patched, and Flipped to Proven

| Target | Package & Source | Property | Original (Real Runtime) | Hypothesis (Default Strategy) | Hypothesis (Guided Strategy) | Patched (ROMI Lean 4) |
|---|---|---|---|---|---|---|
| `Range.range_for_length` | `werkzeug` (`datastructures/range.py:69-83`, `http.py:1486-1501`) | RFC 9110 §14.1.2: suffix range `-suffixLen` on `length > 0` yields `(max(0, length - suffixLen), length)` | **REFUTED** (`bytes=-500` on len 100 → `None`) | Found in 20 calls (`0.058s`) | Found in 20 calls (`0.058s`) | **PROVEN** (`werkzeug-suffix-range-fixed-spec`: RFC suffix contract + explicit-range completeness + `0 ≤ s < e ≤ l` bounds) |
| `_remove_path_dot_segments` | `urllib3` (`util/url.py:323-350`) | RFC 3986 §5.2.4: exact conformance to literal RFC 3986 §5.2.4 `remove_dot_segments` on every path | **REFUTED** (`"a/.."` → `""` vs `"/"`) | **MISSED** (0/50,000 calls, `39.5s`) | Found in 14 calls (`0.049s`) | **PROVEN** (`urllib3-fixed-matches-rfc3986`: exact equivalence `∀ cs, fixed cs = rfc3986 cs` + `urllib3-normalizes-plain-and-middle-dots`) |
| `Base._reverse(::StepRange)` | Julia 1.11.9 (`base/range.jl:1382`, `334-384`) | Reversing any valid `StepRange{Int8, Int8}` preserves element count | **REFUTED** (`Int8(0):Int8(-128):Int8(-128)` len `2 → 0`) | N/A (Python tool) | N/A | **PROVEN** (`julia-ranges-reverse-exact-spec`: `start=stop`, `step=-step`, exact element count & non-empty `stop=start` for all `IntTy`) |
| `packaging.version._cmpkey` | `packaging` (`version.py:1194-1269`) | PEP 440 trailing-zero invariance, non-zero tail preservation & strict stage order (`dev < a < b < rc < stable < post`) | **PROVEN** for all inputs | Bounded check only | Bounded check only | **PROVEN** (no bug) |

---

## 2. Measured Differential-Testing Fidelity & Zero-Hollow Review

Every hand-mirrored Lean model was differentially tested against the real installed runtime across 3 seeds (**150,000 total cases per language**), checked by `romi audit` (zero forbidden tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only), and audited by fresh-context independent reviewers against `REVIEW_PROMPT.md`:

- **Python showcase (`werkzeug` + `urllib3` + `packaging`):**
  - `seed=0`: `50000/50000` agree (`packaging=16666/16666`, `urllib3=16667/16667`, `werkzeug=16667/16667`)
  - `seed=1`: `50000/50000` agree (`packaging=16666/16666`, `urllib3=16667/16667`, `werkzeug=16667/16667`)
  - `seed=2`: `50000/50000` agree (`packaging=16666/16666`, `urllib3=16667/16667`, `werkzeug=16667/16667`)
- **Julia showcase (`Julia 1.11.9` vs. `JuliaLean.Range.Model`):**
  - Notably, the first 50,000-case difftest **caught a real model bug** in `stepRangeLast`'s empty-range branch (`a - st` vs. Julia 1.11.9's actual `steprange_last_empty` `a - 1` / `a + 1`), demonstrating why ROMI requires ≥50,000-case difftesting before trusting hand-mirrored proofs. After fixing `stepRangeLast`, all 3 seeds reach `150000/150000` agreement across all 8 fields (`first`, `step`, `last`, `length` for both `r` and `reverse(r)`).
- **Independent Zero-Hollow Review (`review.tsv`):**
  - Pass 1 flagged 11 issues (stale line citations, RFC 3986 over-claims, and properties defeated by broken stubs).
  - Pass 2 reached `8/10 FAITHFUL`, flagging 2 weak `urllib3` properties (`id` / no-pop stubs).
  - Pass 3 reached **10/10 `FAITHFUL`** (8/8 Python + 2/2 Julia) after strengthening `urllib3` to exact RFC 3986 equivalence (`urllib3-fixed-matches-rfc3986`) and middle-dot normalization (`urllib3-normalizes-plain-and-middle-dots`).

---

## 3. Honest Takeaway: Where ROMI Beats Hypothesis

1. **Unstructured / syntactic inputs:** Hypothesis with a standard `st.text()` strategy burned **50,000 calls and 39.5 seconds** on `urllib3._remove_path_dot_segments` without ever generating a single path ending in `"/.."`. A human only gets Hypothesis to catch it *after* already knowing which syntactic suffix is suspicious.
2. **Proving the patch actually fixes every case:** Even when Hypothesis finds a bug in 50ms (as in `werkzeug`), after you write the fix Hypothesis can only say *"I didn't find another failure in 10,000 samples."* ROMI flips the **exact same universally quantified theorem** from `REFUTED` to `PROVEN`, verified by Lean 4's kernel with zero escapes and independently reviewed as `FAITHFUL`.
3. **One tool across languages:** The exact same `romi audit`, `romi verify`, `Romi.Registry`, and `REVIEW_PROMPT.md` pipeline verified both Python (`PyLean`) and Julia (`JuliaLean`) with zero changes to ROMI Core.
