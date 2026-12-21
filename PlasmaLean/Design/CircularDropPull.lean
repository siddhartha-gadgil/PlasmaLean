/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPull

/-! # Measure of bad parameters when the inverse bound holds on a retained set -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open MeasureTheory MeasureTheory.Measure Set

theorem pull_on (g : ℝ → ℝ) (s t : Set ℝ) {L : ℝ} (hp : 0 ≤ L)
    (inv : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ L * dist (g x) (g y)) :
    volume (s ∩ g ⁻¹' t) ≤ ENNReal.ofReal L * volume t := by
  have inj : InjOn g s := by
    intro x hx y hy eq
    have h := inv x hx y hy
    rw [eq,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  let f := Function.invFunOn g s
  have fi : LeftInvOn f g s := inj.leftInvOn_invFunOn
  have lip : LipschitzOnWith (Real.toNNReal L) f (t ∩ g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨_,x,hx,rfl⟩ _ ⟨_,y,hy,rfl⟩
    rw [fi hx,fi hy,Real.coe_toNNReal _ hp]
    exact inv x hx y hy
  have sub : s ∩ g ⁻¹' t ⊆ f '' (t ∩ g '' s) :=
    fun x hx => ⟨g x,⟨hx.2,mem_image_of_mem _ hx.1⟩,fi hx.1⟩
  have ht : volume (t ∩ g '' s) ≤ volume t := measure_mono inter_subset_left
  refine (measure_mono sub).trans (le_trans ?_ (mul_le_mul_right ht (ENNReal.ofReal L)))
  simpa [hausdorffMeasure_real,ENNReal.ofReal] using
    lip.hausdorffMeasure_image_le (d := 1) zero_le_one

end PlasmaLean.Circular.CoilControl
