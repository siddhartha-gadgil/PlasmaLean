/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MirrorSublevelAction
public import PlasmaLean.Theory.Geometry.ActionFaceBarrier

/-!
# Sharp field-error tests for mirror-action barriers

Use the same arclength interval for both traces. Height shifts enclose the
clipped integral, even at flat turning points. Only the start and possible
first hits need a field comparison. The dynamical budget concerns the actual
action and does not follow from a field comparison alone.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Kinetic.RobustMirrorFaces

open MeasureTheory Real Set MirrorSublevelAction ActionFaceBarrier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A measurable field profile bounded below on the comparison interval. -/
def Regular (μ : Measure X) (B : X → ℝ) : Prop :=
  AEMeasurable B μ ∧ ∃ b : ℝ, ∀ᵐ x ∂μ, b ≤ B x

/-- No slope or nondegeneracy condition is needed for integrability. -/
theorem Regular.speed {B : X → ℝ} (hb : Regular μ B) (h : ℝ) :
    Integrable (fun x => √(2 * (h - B x))) μ := by
  obtain ⟨hm, b, hf⟩ := hb
  have hs : AEMeasurable (fun x => √(2 * (h - B x))) μ := by fun_prop
  apply Integrable.of_bound hs.aestronglyMeasurable (√(2 * (h - b)))
  filter_upwards [hf] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Enclose the perturbed action by shifting only the reference height. -/
theorem enclose {B C : X → ℝ} (hb : Regular μ B) (hc : Regular μ C)
    {d : ℝ} (he : ∀ᵐ x ∂μ, |C x - B x| ≤ d) (h : ℝ) :
    action μ C h ∈ Icc (action μ B (h - d)) (action μ B (h + d)) := by
  constructor
  · apply integral_mono_ae (hb.speed _) (hc.speed _)
    filter_upwards [he] with x hx
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).2])
  · apply integral_mono_ae (hc.speed _) (hb.speed _)
    filter_upwards [he] with x hx
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).1])

/-- A constant change of field attains the corresponding endpoint exactly. -/
theorem attain (μ : Measure X) (B : X → ℝ) (d h : ℝ) :
    action μ (fun x => B x + d) h = action μ B (h - d) := by
  unfold action
  apply integral_congr_ae
  filter_upwards with x
  rw [show h - (B x + d) = h - d - B x by ring]

/-- If the two shifted reference gaps exceed the actual drift, a first hit
is impossible. Radius may be reversed for a decreasing reference action. -/
theorem stays {r h : ℝ → ℝ} {B C : ℝ → X → ℝ} {d : ℝ → ℝ}
    {lo hi T D : ℝ} (cont : ContinuousOn r (Icc 0 T)) (start : r 0 ∈ Ioo lo hi)
    (birth : Regular μ (B 0) ∧ Regular μ (C 0) ∧ ∀ᵐ x ∂μ, |C 0 x - B 0 x| ≤ d 0)
    (hit : ∀ t ∈ Icc 0 T, (r t = lo ∨ r t = hi) → (∀ s ∈ Icc 0 t, r s ∈ Icc lo hi) →
      Regular μ (B t) ∧ Regular μ (C t) ∧ (∀ᵐ x ∂μ, |C t x - B t x| ≤ d t) ∧
      |action μ (C t) (h t) - action μ (C 0) (h 0)| ≤ D)
    (inner : ∀ t ∈ Icc 0 T, r t = lo →
      action μ (B t) (h t + d t) + D < action μ (B 0) (h 0 - d 0))
    (outer : ∀ t ∈ Icc 0 T, r t = hi →
      action μ (B 0) (h 0 + d 0) + D < action μ (B t) (h t - d t)) :
    ∀ t ∈ Icc 0 T, r t ∈ Ioo lo hi := by
  intro s hs
  by_contra hout
  obtain ⟨t, ht, edge, inBand⟩ := first_hit_of_departure cont start hs hout
  obtain ⟨hb, hc, he, hd⟩ := hit t ht edge inBand
  have a := enclose birth.1 birth.2.1 birth.2.2 (h 0)
  have b := enclose hb hc he (h t)
  rcases edge with left | right
  · linarith only [a.1, b.2, (abs_le.mp hd).1, inner t ht left]
  · linarith only [a.2, b.1, (abs_le.mp hd).2, outer t ht right]

/-- A step budget is only required while the current label lies in the
working sublevel. This includes the step that might overshoot the boundary. -/
theorem finite_bounces (A : ℕ → ℝ) {D ceiling : ℝ} {N : ℕ} (hd : 0 ≤ D)
    (margin : A 0 + N * D < ceiling)
    (step : ∀ n < N, A n < ceiling → A (n+1) ≤ A n + D) :
    ∀ n ≤ N, A n ≤ A 0 + n * D ∧ A n < ceiling := by
  intro n hn
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, le_refl, true_and]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd)) margin
  | succ n ih =>
    obtain ⟨bound, inside⟩ := ih (Nat.le_of_succ_le hn)
    have nextBound : A (n+1) ≤ A 0 + ↑(n+1 : ℕ) * D := by
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (step n hn inside).trans (add_le_add_left bound _)
    exact ⟨nextBound, lt_of_le_of_lt (nextBound.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hd) _)) margin⟩

/-- A nonzero error with linear accumulation realizes the upper bound. -/
theorem linear_sanity (n : ℕ) (hn : n ≤ 9) :
    (n : ℝ) ≤ 0 + n * 1 ∧ (n : ℝ) < 10 := by
  simpa using finite_bounces (fun j => (j : ℝ)) (D := 1) (ceiling := 10) (N := 9)
    (by norm_num) (by norm_num) (by intros; simp) n hn

end PlasmaLean.Kinetic.RobustMirrorFaces
