import JuliaLean.Core
import JuliaLean.Range.Model

/-!
ROMI Showcase #4 (Julia): `Base._reverse(::OrdinalRange, ::Colon)` (`base/range.jl:1382`)
and `Base.StepRange` (`base/range.jl:334-384`) in Julia 1.11.9.

Demonstrates the exact same ROMI workflow (`Romi.Registry`, `Romi.Audit`, zero-hollow
review, and Refute -> Patch -> Flip-to-Proven) on Julia 1.11.9 via `JuliaLean`.
-/

namespace UserModels.JuliaRangeReverse

open JuliaLean JuliaLean.Range

/-- Property 1 (Refuted on real Julia 1.11.9): Reversing any successfully constructed
`StepRange{Int8, Int8}` preserves its exact mathematical element count. -/
def JuliaReversePreservesCount : Prop :=
  ∀ (a st b : Int) (r : StepRng),
    inRange .i8 a → inRange .i8 st → inRange .i8 b →
    mkStepRange .i8 a st b = .ok r →
    match reverseWrapping r with
    | .ok r' => trueCount r'.start r'.step r'.stop = trueCount r.start r.step r.stop
    | .error _ => False

theorem juliaReversePreservesCount_refuted : ¬ JuliaReversePreservesCount := by
  intro h
  have h1 := h 0 (-128) (-128) ⟨.i8, 0, -128, -128⟩
    (by simp [inRange, IntTy.minVal, IntTy.maxVal, IntTy.i8])
    (by simp [inRange, IntTy.minVal, IntTy.maxVal, IntTy.i8])
    (by simp [inRange, IntTy.minVal, IntTy.maxVal, IntTy.i8])
    rfl
  have h2 : reverseWrapping ⟨.i8, 0, -128, -128⟩ = .ok ⟨.i8, -128, -128, -127⟩ := rfl
  rw [h2] at h1
  dsimp only at h1
  have h3 : trueCount (-128) (-128) (-127) = 0 := rfl
  have h4 : trueCount 0 (-128) (-128) = 2 := rfl
  rw [h3, h4] at h1
  omega

/-- Helper: `trueCount a st (stepRangeLast a st b) = trueCount a st b` for `st ≠ 0`. -/
private theorem trueCount_stepRangeLast (a st b : Int) (hne : st ≠ 0) :
    trueCount a st (stepRangeLast a st b) = trueCount a st b := by
  dsimp only [stepRangeLast, trueCount]
  by_cases hpos : st > 0
  · simp only [hpos, ↓reduceIte]
    by_cases hba : b < a
    · have hlt : a - 1 < a := by omega
      simp [hba, hlt]
    · simp only [hba, ↓reduceIte]
      have hq : 0 ≤ (b - a) / st := Int.ediv_nonneg (by omega) (by omega)
      have hm : 0 ≤ ((b - a) / st) * st := Int.mul_nonneg hq (by omega)
      have hnl : ¬ (a + ((b - a) / st) * st < a) := by omega
      simp only [hnl, ↓reduceIte]
      have hd : a + ((b - a) / st) * st - a = ((b - a) / st) * st := by omega
      rw [hd, Int.mul_ediv_cancel _ (by omega)]
  · have hneg : st < 0 := by omega
    simp only [hpos, hneg, ↓reduceIte]
    by_cases hba : b > a
    · have hgt : a + 1 > a := by omega
      simp [hba, hgt]
    · simp only [hba, ↓reduceIte]
      have hq : 0 ≤ (a - b) / (-st) := Int.ediv_nonneg (by omega) (by omega)
      have hm : 0 ≤ ((a - b) / (-st)) * (-st) := Int.mul_nonneg hq (by omega)
      have hng : ¬ (a - ((a - b) / (-st)) * (-st) > a) := by omega
      simp only [hng, ↓reduceIte]
      have hd : a - (a - ((a - b) / (-st)) * (-st)) = ((a - b) / (-st)) * (-st) := by omega
      rw [hd, Int.mul_ediv_cancel _ (by omega)]

/-- Helper: reversing the non-wrapping progression preserves exact count for `st > 0`. -/
private theorem reverseExact_count_pos (a st b : Int) (hst : st > 0) :
    trueCount (stepRangeLast a st b) (-st) a = trueCount a st b := by
  dsimp only [stepRangeLast, trueCount]
  have hneg : ¬ (-st > 0) := by omega
  have hneg_lt : -st < 0 := by omega
  have hneg_neg : -(-st) = st := by omega
  simp only [hst, hneg, hneg_lt, hneg_neg, ↓reduceIte]
  by_cases hba : b < a
  · have hgt : a > a - 1 := by omega
    simp [hba, hgt]
  · simp only [hba, ↓reduceIte]
    have hq_nonneg : 0 ≤ (b - a) / st := Int.ediv_nonneg (by omega) (by omega)
    have hmul_nonneg : 0 ≤ ((b - a) / st) * st := Int.mul_nonneg hq_nonneg (by omega)
    have hnot_gt : ¬ (a > a + ((b - a) / st) * st) := by omega
    simp only [hnot_gt, ↓reduceIte]
    have hdiff : a + ((b - a) / st) * st - a = ((b - a) / st) * st := by omega
    rw [hdiff, Int.mul_ediv_cancel _ (by omega)]

/-- Helper: reversing the non-wrapping progression preserves exact count for `st < 0`. -/
private theorem reverseExact_count_neg (a st b : Int) (hst : st < 0) :
    trueCount (stepRangeLast a st b) (-st) a = trueCount a st b := by
  dsimp only [stepRangeLast, trueCount]
  have hnot_pos : ¬ (st > 0) := by omega
  have hneg_pos : -st > 0 := by omega
  simp only [hnot_pos, hst, hneg_pos, ↓reduceIte]
  by_cases hba : b > a
  · have hlt : a < a + 1 := by omega
    simp [hba, hlt]
  · simp only [hba, ↓reduceIte]
    have hq_nonneg : 0 ≤ (a - b) / (-st) := Int.ediv_nonneg (by omega) (by omega)
    have hmul_nonneg : 0 ≤ ((a - b) / (-st)) * (-st) := Int.mul_nonneg hq_nonneg (by omega)
    have hnot_lt : ¬ (a < a - ((a - b) / (-st)) * (-st)) := by omega
    simp only [hnot_lt, ↓reduceIte]
    have hdiff : a - (a - ((a - b) / (-st)) * (-st)) = ((a - b) / (-st)) * (-st) := by omega
    rw [hdiff, Int.mul_ediv_cancel _ (by omega)]

/-- Helper: on any non-empty range, reversing reaches `a` as its exact last element. -/
private theorem reverseExact_stop_nonempty (a st b : Int) (hne : st ≠ 0)
    (hnonempty : trueCount a st b > 0) :
    stepRangeLast (stepRangeLast a st b) (-st) a = a := by
  dsimp only [stepRangeLast, trueCount] at hnonempty ⊢
  by_cases hpos : st > 0
  · simp only [hpos, ↓reduceIte] at hnonempty ⊢
    by_cases hba : b < a
    · simp [hba] at hnonempty
    · simp only [hba, ↓reduceIte]
      have hn1 : ¬ (-st > 0) := by omega
      have hn2 : -st < 0 := by omega
      have hn3 : -(-st) = st := by omega
      have hq : 0 ≤ (b - a) / st := Int.ediv_nonneg (by omega) (by omega)
      have hm : 0 ≤ ((b - a) / st) * st := Int.mul_nonneg hq (by omega)
      have hng : ¬ (a > a + ((b - a) / st) * st) := by omega
      simp only [hn1, hn2, hn3, hng, ↓reduceIte]
      have hd : a + ((b - a) / st) * st - a = ((b - a) / st) * st := by omega
      rw [hd, Int.mul_ediv_cancel _ (by omega)]
      omega
  · have hneg : st < 0 := by omega
    simp only [hpos, hneg, ↓reduceIte] at hnonempty ⊢
    by_cases hba : b > a
    · simp [hba] at hnonempty
    · simp only [hba, ↓reduceIte]
      have hn2 : -st > 0 := by omega
      have hq : 0 ≤ (a - b) / (-st) := Int.ediv_nonneg (by omega) (by omega)
      have hm : 0 ≤ ((a - b) / (-st)) * (-st) := Int.mul_nonneg hq (by omega)
      have hnl : ¬ (a < a - ((a - b) / (-st)) * (-st)) := by omega
      simp only [hn2, hnl, ↓reduceIte]
      have hd : a - (a - ((a - b) / (-st)) * (-st)) = ((a - b) / (-st)) * (-st) := by omega
      rw [hd, Int.mul_ediv_cancel _ (by omega)]
      omega

/-- Property 2 (Flipped to Proven after patching step negation): Full reversal specification —
reversing ANY successfully constructed `StepRange` with non-wrapping step negation:
1. sets `r'.start = r.stop` and `r'.step = -r.step` (defeating identity `fun r => .ok r`!),
2. preserves the exact mathematical element count, and
3. sets `r'.stop = r.start` on every non-empty range. -/
def JuliaReverseExactSpec : Prop :=
  ∀ (t : IntTy) (a st b : Int) (r : StepRng),
    mkStepRange t a st b = .ok r →
    match reverseExact r with
    | .ok r' =>
      r'.start = r.stop ∧
      r'.step = -r.step ∧
      trueCount r'.start r'.step r'.stop = trueCount r.start r.step r.stop ∧
      (trueCount r.start r.step r.stop > 0 → r'.stop = r.start)
    | .error _ => False

theorem juliaReverseExactSpec_proven : JuliaReverseExactSpec := by
  intro t a st b r hr
  unfold mkStepRange at hr
  by_cases hz : (st == 0) = true
  · simp [hz] at hr
  · simp [hz] at hr
    subst hr
    have hne : st ≠ 0 := by simpa using hz
    have hneg_ne : -st ≠ 0 := by omega
    unfold reverseExact
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [trueCount_stepRangeLast (stepRangeLast a st b) (-st) a hneg_ne]
      rw [trueCount_stepRangeLast a st b hne]
      have hpos_or_neg : st > 0 ∨ st < 0 := by omega
      rcases hpos_or_neg with hpos | hneg
      · exact reverseExact_count_pos a st b hpos
      · exact reverseExact_count_neg a st b hneg
    · intro hne_cnt
      rw [trueCount_stepRangeLast a st b hne] at hne_cnt
      exact reverseExact_stop_nonempty a st b hne hne_cnt

end UserModels.JuliaRangeReverse
