/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTagBinary
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrated tag entropy and first-hit reset bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m : X → ℝ}

/-- Hypotheses for a selected density dominated by the full population. -/
structure TagData (μ : Measure X) (f g m : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  le : ∀ x, g x ≤ f x
  pos : ∀ x, 0 < m x
  total : Integrable f μ
  selected : Integrable g μ
  ref : AEStronglyMeasurable m μ
  cost : Integrable (fun x => entropy (f x) (m x)) μ

private theorem entropy_meas {a b : X → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => entropy (a x) (b x)) μ :=
  ((ha.mul (ha.aemeasurable.div hb.aemeasurable).log.aestronglyMeasurable).sub ha).add hb

/-- The total tag entropy requires no new integrability hypothesis. -/
theorem TagData.integrable (h : TagData μ f g m) :
    Integrable (fun x => tagEntropy (f x) (g x) (m x)) μ := by
  have hu := ((h.total.add h.selected).div_const 3).aestronglyMeasurable
  have hw := (((h.total.const_mul 2).sub h.selected).div_const 3).aestronglyMeasurable
  have b := (h.ref.aemeasurable.div_const 2).aestronglyMeasurable
  apply (h.cost.add (h.total.const_mul tagBase)).mono'
    ((entropy_meas hu b).add (entropy_meas hw b))
  apply ae_of_all
  intro x
  have p := h.nonneg x
  have q := h.le x
  have z : 0 ≤ tagEntropy (f x) (g x) (m x) := by
    rw [tag_formula p q (h.pos x)]
    apply add_nonneg
    · simpa using dual (p.trans q) (h.pos x) 0
    exact mul_nonneg (p.trans q) (binary_bounds (tag_fraction p q).1).1
  change ‖tagEntropy (f x) (g x) (m x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg z]
  exact sub_nonneg.mp (tag_deficit p q (h.pos x)).1

/-- T3 in integral form. -/
theorem TagData.split (h : TagData μ f g m) :
    (∫ x, tagEntropy (f x) (g x) (m x) ∂μ) =
    (∫ x, entropy (f x) (m x) ∂μ) + ∫ x, f x * binaryCost (tagP (f x) (g x)) ∂μ := by
  rw [add_comm,← sub_eq_iff_eq_add,← integral_sub h.integrable h.cost]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [tag_formula (h.nonneg x) (h.le x) (h.pos x),add_sub_cancel_left]

/-- The fully selected and the completely unselected portions have the same
per-particle excess, including on the exterior wall. -/
theorem TagData.endpoint (h : TagData μ f g m) (e : ∀ x, g x = 0 ∨ g x = f x) :
    (∫ x, tagEntropy (f x) (g x) (m x) ∂μ) =
      (∫ x, entropy (f x) (m x) ∂μ) + tagBase * ∫ x, f x ∂μ := by
  rw [← integral_const_mul,← integral_add h.cost (h.total.const_mul tagBase)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have p := (h.nonneg x).trans (h.le x)
  rcases e x with a|a
  · simp only [a,tag_zero p (h.pos x)]
  simp only [a,tag_full p (h.pos x)]

/-- Terminal deficit in T8. Outside A the endpoint cost is unchanged. -/
theorem TagData.terminal (h : TagData μ f g m) {A : Set X} (ma : MeasurableSet A)
    (off : ∀ x ∉ A, g x = 0) :
    (∫ x, entropy (f x) (m x) ∂μ) + tagBase * (∫ x, f x ∂μ) -
      tagRate * (∫ x in A, f x - g x ∂μ) ≤
      ∫ x, tagEntropy (f x) (g x) (m x) ∂μ := by
  have d : Integrable (A.indicator (fun x => f x - g x)) μ :=
    (h.total.sub h.selected).indicator ma
  have c : Integrable (fun x => entropy (f x) (m x)+tagBase*f x) μ :=
    h.cost.add (h.total.const_mul tagBase)
  rw [← integral_indicator ma,← integral_const_mul,← integral_const_mul,
    ← integral_add h.cost (h.total.const_mul tagBase),
    ← integral_sub c (d.const_mul tagRate)]
  refine integral_mono (c.sub (d.const_mul tagRate)) h.integrable ?_
  · intro x
    dsimp only
    by_cases p : x ∈ A
    · rw [indicator_of_mem p]
      exact sub_le_comm.mp (tag_deficit (h.nonneg x) (h.le x) (h.pos x)).2.2
    rw [indicator_of_notMem p,off x p,tag_zero ((h.nonneg x).trans (h.le x)) (h.pos x)]
    simp


/-- Discarding the selection on a measurable first-hit set preserves the data. -/
theorem TagData.discard (h : TagData μ f g m) {A : Set X} (ma : MeasurableSet A) :
    TagData μ f (Aᶜ.indicator g) m := by
  refine ⟨fun x => indicator_nonneg (fun y _ => h.nonneg y) x,?_,h.pos,h.total,
    h.selected.indicator ma.compl,h.ref,h.cost⟩
  intro x
  by_cases p : x ∈ Aᶜ
  · rw [indicator_of_mem p]
    exact h.le x
  rw [indicator_of_notMem p]
  exact (h.nonneg x).trans (h.le x)

/-- Only the first-hit set A loses labels in a flight. Its integrated reset
cost is bounded by the selected mass on A, with no crossing multiplicity. -/
theorem TagData.reset (h : TagData μ f g m) {A : Set X} (ma : MeasurableSet A) :
    |(∫ x, tagEntropy (f x) (Aᶜ.indicator g x) (m x) ∂μ) -
      (∫ x, tagEntropy (f x) (g x) (m x) ∂μ)| ≤ tagRate * ∫ x in A, g x ∂μ := by
  have h' := h.discard ma
  rw [← integral_indicator ma,← integral_const_mul,← integral_sub h'.integrable h.integrable,
    ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (h'.integrable.sub h.integrable).norm
    ((h.selected.indicator ma).const_mul _) ?_
  intro x
  simp only [Real.norm_eq_abs]
  by_cases p : x ∈ A
  · rw [indicator_of_notMem (show x ∉ Aᶜ from fun e => e p),indicator_of_mem p]
    exact tag_reset (h.nonneg x) (h.le x) (h.pos x)
  rw [indicator_of_mem (show x ∈ Aᶜ from p),indicator_of_notMem p]
  simp

/-- Express the terminal unselected mass through the signed inventory change
and the first-hit balance, as in T8. -/
theorem TagData.inventory (h : TagData μ f g m) {A : Set X} {N G : ℝ}
    (mass : (∫ x in A, g x ∂μ) + G = N) :
    (∫ x in A, f x - g x ∂μ) = (∫ x in A, f x ∂μ) - N + G := by
  rw [integral_sub h.total.integrableOn h.selected.integrableOn]
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
