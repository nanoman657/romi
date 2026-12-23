import PyLean.Core
import PyLean.RangeSlice.Model

/-!
ROMI Showcase #1: `werkzeug.datastructures.Range.range_for_length`
(`werkzeug/datastructures/range.py:69-83`) and `werkzeug.http.is_byte_range_valid`
(`werkzeug/http.py:1486-1501`).

Demonstrates the full Refute -> Patch -> Flip-to-Proven loop on a real RFC 9110 §14.1.2
suffix byte-range bug in installed `werkzeug`.
-/

namespace UserModels.WerkzeugRange

open PyLean

/-- Mirror of `werkzeug.http.is_byte_range_valid` (`werkzeug/http.py:1486-1501`). -/
def isByteRangeValid (start stop length : Option Int) : Bool :=
  if start.isNone != stop.isNone then
    false
  else
    match start, stop, length with
    | none, none, none => true
    | none, none, some l => decide (l ≥ 0)
    | some s, some e, none => decide (0 ≤ s ∧ s < e)
    | some s, some e, some l =>
      if s ≥ e then false else decide (0 ≤ s ∧ s < l)
    | _, _, _ => false

/-- Mirror of `werkzeug.datastructures.Range.range_for_length`
(`werkzeug/datastructures/range.py:69-83`). -/
def rangeForLength (units : String) (ranges : List (Int × Option Int))
    (length : Option Int) : Option (Int × Int) :=
  if units != "bytes" then
    none
  else
    match length, ranges with
    | some l, [(start0, end0)] =>
      let (s, e) := match end0 with
        | none =>
          let s' := if start0 < 0 then start0 + l else start0
          (s', l)
        | some e0 => (start0, e0)
      if isByteRangeValid (some s) (some e) (some l) then
        some (s, min e l)
      else
        none
    | _, _ => none

/-- Patched `range_for_length` implementing RFC 9110 §14.1.2 suffix clamping:
when `start0 < 0` and `end0 = none`, clamp `start = max 0 (start0 + l)`. -/
def rangeForLengthFixed (units : String) (ranges : List (Int × Option Int))
    (length : Option Int) : Option (Int × Int) :=
  if units != "bytes" then
    none
  else
    match length, ranges with
    | some l, [(start0, end0)] =>
      let (s, e) := match end0 with
        | none =>
          let s' := if start0 < 0 then max 0 (start0 + l) else start0
          (s', l)
        | some e0 => (start0, e0)
      if isByteRangeValid (some s) (some e) (some l) then
        some (s, min e l)
      else
        none
    | _, _ => none

/-- Property 1 (Proven): Complete specification of `range_for_length` (bounds soundness +
exact explicit-range completeness) and `is_byte_range_valid` (including `None` branches).
Defeats constant/`none`/`false` stubs. -/
def WerkzeugRangeExactSpec : Prop :=
  (∀ (units : String) (ranges : List (Int × Option Int)) (l s e : Int),
    rangeForLength units ranges (some l) = some (s, e) →
    0 ≤ s ∧ s < e ∧ e ≤ l) ∧
  (∀ (s0 e0 l : Int),
    0 ≤ s0 → s0 < e0 → s0 < l →
    rangeForLength "bytes" [(s0, some e0)] (some l) = some (s0, min e0 l)) ∧
  (∀ (l : Int),
    isByteRangeValid none none none = true ∧
    isByteRangeValid none none (some l) = decide (l ≥ 0) ∧
    isByteRangeValid (some l) none (some l) = false)

theorem werkzeugRangeExactSpec_proven : WerkzeugRangeExactSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro units ranges l s e h
    unfold rangeForLength at h
    by_cases hu : units != "bytes"
    · simp [hu] at h
    · simp [hu] at h
      cases ranges with
      | nil => simp at h
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at h
        | nil =>
          rcases p with ⟨start0, end0⟩
          cases end0 with
          | none =>
            dsimp only at h
            generalize hs' : (if start0 < 0 then start0 + l else start0) = s' at h
            by_cases hv : isByteRangeValid (some s') (some l) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : s' ≥ l
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h
          | some e0 =>
            dsimp only at h
            by_cases hv : isByteRangeValid (some start0) (some e0) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : start0 ≥ e0
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h
  · intro s0 e0 l hs hse hsl
    unfold rangeForLength isByteRangeValid
    have hge : ¬ (s0 ≥ e0) := by omega
    have hdec : decide (0 ≤ s0 ∧ s0 < l) = true := decide_eq_true ⟨hs, hsl⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.isNone_some, hge, hdec]
  · intro l
    simp [isByteRangeValid]

/-- Property 2 (Refuted on real werkzeug): RFC 9110 §14.1.2 requires that any
positive suffix-length `-suffixLen` against a positive `length` is satisfiable
and yields `(max 0 (length - suffixLen), length)`. -/
def WerkzeugSuffixRangeSatisfiable : Prop :=
  ∀ (suffixLen length : Int), suffixLen > 0 → length > 0 →
    rangeForLength "bytes" [(-suffixLen, none)] (some length) =
      some (max 0 (length - suffixLen), length)

theorem werkzeugSuffixRangeSatisfiable_refuted : ¬ WerkzeugSuffixRangeSatisfiable := by
  intro h
  have h1 := h 500 100 (by omega) (by omega)
  simp [rangeForLength, isByteRangeValid] at h1

/-- Property 3 (Flipped to Proven after 1-line patch): Exact same RFC 9110 §14.1.2
suffix contract holds for ALL positive `suffixLen` and `length` on `rangeForLengthFixed`,
while preserving exact explicit-range completeness and output bounds `0 ≤ s < e ≤ l`. -/
def WerkzeugSuffixRangeFixedSpec : Prop :=
  (∀ (suffixLen length : Int), suffixLen > 0 → length > 0 →
    rangeForLengthFixed "bytes" [(-suffixLen, none)] (some length) =
      some (max 0 (length - suffixLen), length)) ∧
  (∀ (s0 e0 l : Int), 0 ≤ s0 → s0 < e0 → s0 < l →
    rangeForLengthFixed "bytes" [(s0, some e0)] (some l) = some (s0, min e0 l)) ∧
  (∀ (units : String) (ranges : List (Int × Option Int)) (l s e : Int),
    rangeForLengthFixed units ranges (some l) = some (s, e) →
    0 ≤ s ∧ s < e ∧ e ≤ l)

theorem werkzeugSuffixRangeFixedSpec_proven : WerkzeugSuffixRangeFixedSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro suffixLen length hs hl
    unfold rangeForLengthFixed isByteRangeValid
    have hneg : -suffixLen < 0 := by omega
    have heq : max 0 (-suffixLen + length) = max 0 (length - suffixLen) := by omega
    have hlt : ¬ (max 0 (length - suffixLen) ≥ length) := by omega
    have hdec : decide (0 ≤ max 0 (length - suffixLen) ∧ max 0 (length - suffixLen) < length) = true :=
      decide_eq_true (by omega)
    have hmin : min length length = length := by omega
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
      hneg, heq, hlt, hdec, hmin]
  · intro s0 e0 l hs hse hsl
    unfold rangeForLengthFixed isByteRangeValid
    have hge : ¬ (s0 ≥ e0) := by omega
    have hdec : decide (0 ≤ s0 ∧ s0 < l) = true := decide_eq_true ⟨hs, hsl⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.isNone_some, hge, hdec]
  · intro units ranges l s e h
    unfold rangeForLengthFixed at h
    by_cases hu : units != "bytes"
    · simp [hu] at h
    · simp [hu] at h
      cases ranges with
      | nil => simp at h
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at h
        | nil =>
          rcases p with ⟨start0, end0⟩
          cases end0 with
          | none =>
            dsimp only at h
            generalize hs' : (if start0 < 0 then max 0 (start0 + l) else start0) = s' at h
            by_cases hv : isByteRangeValid (some s') (some l) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : s' ≥ l
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h
          | some e0 =>
            dsimp only at h
            by_cases hv : isByteRangeValid (some start0) (some e0) (some l) = true
            · simp [hv] at h
              rcases h with ⟨rfl, rfl⟩
              unfold isByteRangeValid at hv
              by_cases hge : start0 ≥ e0
              · simp [hge] at hv
              · simp [hge] at hv
                omega
            · simp [hv] at h

end UserModels.WerkzeugRange
