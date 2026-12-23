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
