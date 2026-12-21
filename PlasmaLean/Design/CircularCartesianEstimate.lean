/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianField

/-! # Uniform Biot–Savart bound including the winding itself -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric

theorem kernel_bound (x y j : Space) :
    ‖currentKernel x y j‖ ≤ (‖x-y‖^2)⁻¹ * ‖j‖ := by
  unfold currentKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_cross_le j (x-y)) (by positivity))
  by_cases h : ‖x-y‖ = 0
  · simp [h]
  · apply le_of_eq
    field_simp

theorem field_bound {J : Space → Space} (μ : ℝ) (ji : Integrable J)
    {C A : ℝ} (cp : 0 ≤ C) (bound : ∀ x, ‖J x‖ ≤ C)
    (localInt : ∀ x : Space, IntegrableOn (fun y => (‖x-y‖^2)⁻¹) (ball x 1) ∧
      (∫ y in ball x 1, (‖x-y‖^2)⁻¹) ≤ A) (x : Space) :
    Integrable (fun y => currentKernel x y (J y)) ∧
    ‖volumeField μ J x‖ ≤ ‖μ/(4*π)‖ * (C*A + ∫ y, ‖J y‖) := by
  let k := fun y : Space => (‖x-y‖^2)⁻¹
  let d := (ball x 1).indicator k
  have di : Integrable d := (localInt x).1.integrable_indicator measurableSet_ball
  have gi := (di.const_mul C).add ji.norm
  have le : ∀ᵐ y ∂volume, ‖currentKernel x y (J y)‖ ≤ C*d y + ‖J y‖ := by
    apply Eventually.of_forall
    intro y
    apply (kernel_bound x y _).trans
    by_cases h : y ∈ ball x 1
    · rw [show d y = (‖x-y‖^2)⁻¹ from indicator_of_mem h k,mul_comm C]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (bound y) (by positivity))
        (norm_nonneg _)
    · rw [show d y = 0 from indicator_of_notMem h k,mul_zero,zero_add]
      have lo : 1 ≤ ‖x-y‖ := by simpa [mem_ball,dist_comm y x,dist_eq_norm] using h
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ lo))
  have meas : AEStronglyMeasurable (fun y => currentKernel x y (J y)) volume := by
    have hc : Continuous (fun y => x-y) := by fun_prop
    have hs : Measurable (fun y => (‖x-y‖^3)⁻¹) := by fun_prop
    exact hs.aestronglyMeasurable.smul (continuous_cross.comp_aestronglyMeasurable
      (ji.aestronglyMeasurable.prodMk hc.aestronglyMeasurable))
  refine ⟨gi.mono' meas le,?_⟩
  rw [volumeField,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_of_norm_le gi le).trans
  simp only [Pi.add_apply]
  rw [integral_add (di.const_mul C) ji.norm, integral_const_mul]
  have q : (∫ y, d y) ≤ A := (integral_indicator measurableSet_ball).trans_le (localInt x).2
  exact add_le_add_left (mul_le_mul_of_nonneg_left q cp) _

end PlasmaLean.Circular.CoilControl
