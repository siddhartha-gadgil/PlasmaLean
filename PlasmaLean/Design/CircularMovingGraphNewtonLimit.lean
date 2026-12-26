/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNewtonSmooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Convergence to the Newton potential as the smoothing radius shrinks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian.Smooth
open Fields Set Filter Topology MeasureTheory Metric

def kernel (x : Space) := 1 / ‖x‖

theorem locallyIntegrable_kernel : LocallyIntegrable kernel volume := by
  have d : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num [d])
    (by norm_num [d]) ?_ (by unfold kernel; exact (by fun_prop : Measurable _).aestronglyMeasurable)
  filter_upwards with x
  simp [kernel,Real.rpow_neg_one,one_div]

theorem kernel_integrable (y : Space) {f : Space → ℝ} (cf : Continuous f)
    (kf : HasCompactSupport f) : Integrable (fun x => f x * kernel (x-y)) := by
  have h := locallyIntegrable_kernel.integrable_smul_left_of_hasCompactSupport
    (cf.comp (Homeomorph.addRight y).continuous) (kf.comp_homeomorph (Homeomorph.addRight y))
  simpa [Function.comp_def] using
    ((measurePreserving_sub_right volume y).integrable_comp h.aestronglyMeasurable).mpr h

theorem scaled_outside {r : ℝ} (pr : 0 < r) {z : Space} (le : r ≤ ‖z‖) :
    r⁻¹ * F (r⁻¹ • z) = kernel z := by
  have h : 1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),le_inv_mul_iff₀ pr,mul_one]
    exact le
  rw [outside h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),kernel]
  have p := pr.trans_le le
  field_simp

theorem scaled_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ z : Space, z ≠ 0 →
    ‖r⁻¹ * F (r⁻¹ • z)‖ ≤ C * ‖kernel z‖ := by
  obtain ⟨M,b⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    regular.continuous.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro r pr z nz
  rcases le_total r ‖z‖ with h|h
  · rw [scaled_outside pr h]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have small : r⁻¹ • z ∈ closedBall (0 : Space) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),
      inv_mul_le_iff₀ pr,mul_one]
    exact h
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),mul_comm,kernel,
    Real.norm_of_nonneg (show 0 ≤ 1 / ‖z‖ by positivity),one_div]
  exact mul_le_mul ((b _ small).trans (le_max_right _ _))
    (by simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr nz) h)
    (by positivity) (by positivity)

theorem potential_limit (y : Space) {f : Space → ℝ} (cf : Continuous f)
    (kf : HasCompactSupport f) :
    Tendsto (fun r : ℝ => ∫ x, f x * (r⁻¹ * F (r⁻¹ • (x-y)))) (𝓝[>] 0)
      (𝓝 (∫ x, f x * kernel (x-y))) := by
  obtain ⟨C,_,bd⟩ := scaled_bound
  have ne : ∀ᵐ x : Space ∂volume, x ≠ y := by simp [ae_iff]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖f x * kernel (x-y)‖)
  · filter_upwards with r
    have c := regular.continuous
    exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r pr
    filter_upwards [ne] with x hx
    rw [norm_mul,norm_mul (f x),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bd r pr _ (sub_ne_zero.mpr hx)) (norm_nonneg _)
  · exact (kernel_integrable y cf kf).norm.const_mul C
  · filter_upwards [ne] with x hx
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds]
      with r hr rd
    rw [scaled_outside hr rd.le]

end PlasmaLean.Circular.CoilControl.Newtonian.Smooth
