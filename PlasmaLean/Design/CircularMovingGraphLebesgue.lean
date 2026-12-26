/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonLimit
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Approximate identity at Lebesgue points in three dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open scoped ENNReal

def scaled (G : Space → ℝ) (y : Space) (r : ℝ) (x : Space) :=
  r⁻¹ ^ 3 * G (r⁻¹ • (x-y))

variable {G u : Space → ℝ} {y x : Space} {r : ℝ}

theorem scaled_mass (G : Space → ℝ) (y : Space) (pr : 0 < r) :
    (∫ x, scaled G y r x) = ∫ x, G x := by
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  unfold scaled
  rw [integral_const_mul,integral_sub_right_eq_self (fun z => G (r⁻¹ • z)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume G pr.le,h3,smul_eq_mul,
    inv_pow,inv_mul_cancel_left₀ (by positivity)]

theorem scaled_off (off : ∀ x, 1 ≤ ‖x‖ → G x = 0) (pr : 0 < r) (hx : r ≤ ‖x-y‖) :
    scaled G y r x = 0 := by
  have b : 1 ≤ ‖r⁻¹ • (x-y)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),le_inv_mul_iff₀ pr,mul_one]
    exact hx
  simp [scaled,off _ b]

theorem scaled_integrable (c : Continuous G) (off : ∀ x, 1 ≤ ‖x‖ → G x = 0)
    (l : LocallyIntegrable u volume) (y : Space) (pr : 0 < r) :
    Integrable (fun x => u x * scaled G y r x) := by
  have cs : Continuous (scaled G y r) := by unfold scaled; fun_prop
  have k : HasCompactSupport (scaled G y r) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r)
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact le_of_not_gt fun h => hx (scaled_off off pr h.le)
  exact l.integrable_smul_right_of_hasCompactSupport cs k

theorem scaled_ae (c : Continuous G) (off : ∀ x, 1 ≤ ‖x‖ → G x = 0)
    (l : LocallyIntegrable u volume) :
    ∀ᵐ y ∂volume, Tendsto (fun r => ∫ x, u x * scaled G y r x) (𝓝[>] 0)
      (𝓝 (u y * ∫ x, G x)) := by
  obtain ⟨M,m⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn c.continuousOn
  have bound (x : Space) : ‖G x‖ ≤ M := by
    by_cases h : ‖x‖ ≤ 1
    · exact m x (by simpa using h)
    rw [off _ (le_of_not_ge h),norm_zero]
    exact (norm_nonneg _).trans (m 0 (by simp))
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume l 1] with y hy
  have a := hy (l := 𝓝[>] (0 : ℝ)) (fun _ : ℝ => y) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (show 0 < r from hr).le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have b := a.const_mul (M * volume.real (ball (0 : Space) 1))
  rw [mul_zero] at b
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ b
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have k : LocallyIntegrable (fun _ : Space => u y) volume := continuous_const.locallyIntegrable
  rw [← scaled_mass G y hr,← integral_const_mul,← integral_sub
    (scaled_integrable c off l y hr) (scaled_integrable c off k y hr)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall y r) (fun x hx => by
    rw [mem_closedBall,dist_eq_norm] at hx
    simp [scaled_off off hr (le_of_not_ge hx)])]
  have it := ((l.sub k).integrableOn_isCompact (isCompact_closedBall y r)).norm
  refine (norm_integral_le_of_norm_le (it.const_mul (r⁻¹ ^ 3 * M)) ?_).trans ?_
  · filter_upwards with x
    rw [← sub_mul,norm_mul,scaled,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 3)]
    rw [mul_comm ‖u x - u y‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _) (by positivity))
      (norm_nonneg _)
  · have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    simp only [integral_const_mul,id_eq,Pi.sub_apply,setAverage_eq,
      Measure.addHaar_real_closedBall volume y hr.le,h3,smul_eq_mul]
    have pos : 0 < volume.real (ball (0 : Space) 1) := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
    exact le_of_eq (by field_simp)

end PlasmaLean.Circular.CoilControl.Newtonian
