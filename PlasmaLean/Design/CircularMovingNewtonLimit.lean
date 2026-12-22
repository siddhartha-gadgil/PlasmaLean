/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonLp

/-! # Shrinking the pole in the exterior Green identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open Fields.QSRank Forms Vacuum SmoothBoundary

def mass : ℝ := ∫ x, g x

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_ne_zero continuous_g
    (continuous_g.integrable_of_hasCompactSupport compact_g) nonneg positive.ne'

def density (y : Space) (r : ℝ) (x : Space) := r⁻¹ ^ 3 * g (r⁻¹ • (x-y))

theorem density_zero {x y : Space} {r : ℝ} (pr : 0 < r) (h : r ≤ ‖x-y‖) :
    density y r x = 0 := by
  have b : 1 ≤ ‖r⁻¹ • (x-y)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),le_inv_mul_iff₀ pr,mul_one]
    exact h
  simp [density,outside_g b]

theorem density_integrable (y : Space) {r : ℝ} (pr : 0 < r)
    {u : Space → ℝ} (cu : Continuous u) :
    Integrable (fun x => u x * -density y r x) := by
  have c : Continuous (density y r) := continuous_const.mul
    (continuous_g.comp (by fun_prop : Continuous (fun x : Space => r⁻¹ • (x-y))))
  apply (cu.mul c.neg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r)
  intro x hx
  by_contra h
  rw [mem_closedBall,dist_eq_norm] at h
  exact hx (by simp [density_zero pr (le_of_not_ge h)])

theorem density_mass (y : Space) {r : ℝ} (pr : 0 < r) :
    (∫ x, density y r x) = mass := by
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  unfold density mass
  rw [integral_const_mul,integral_sub_right_eq_self (fun z => g (r⁻¹ • z)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume g pr.le,h3,smul_eq_mul,
    inv_pow,inv_mul_cancel_left₀ (by positivity)]

theorem density_limit (y : Space) {u : Space → ℝ} (cu : Continuous u) :
    Tendsto (fun r => ∫ x, u x * -density y r x) (𝓝[>] 0) (𝓝 (-mass * u y)) := by
  rw [Metric.tendsto_nhds]
  intro ε pe
  obtain ⟨δ,pd,near⟩ := Metric.continuousAt_iff.mp (cu.continuousAt (x := y))
    (ε/2/mass) (by have := mass_pos; positivity)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  have ig : Integrable (density y r) := by
    simpa using (density_integrable y hr (continuous_const (y := (1:ℝ)))).neg
  have e : -mass * u y = ∫ x, u y * -density y r x := by
    rw [integral_const_mul,integral_neg,density_mass y hr,mul_comm]
  rw [e,dist_eq_norm,← integral_sub (density_integrable y hr cu) (density_integrable y hr (continuous_const (y := u y)))]
  refine (norm_integral_le_of_norm_le (ig.const_mul (ε/2/mass)) ?_).trans_lt ?_
  · filter_upwards with x
    rw [← sub_mul,norm_mul,norm_neg]
    have gx : 0 ≤ density y r x := mul_nonneg (by positivity : 0 ≤ r⁻¹ ^ 3) (nonneg _)
    rw [Real.norm_of_nonneg gx]
    by_cases h : r ≤ ‖x-y‖
    · simp [density_zero hr h]
    have m := near (show dist x y < δ by rw [dist_eq_norm]; exact (not_le.mp h).trans rd)
    rw [dist_eq_norm] at m
    exact mul_le_mul_of_nonneg_right m.le gx
  · rw [integral_const_mul,density_mass y hr,div_mul_cancel₀ _ mass_pos.ne']
    exact half_lt_self pe

end PlasmaLean.Circular.CoilControl.Newtonian
