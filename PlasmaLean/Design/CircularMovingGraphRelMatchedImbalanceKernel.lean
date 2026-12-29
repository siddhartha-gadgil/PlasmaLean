/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceBlending

/-! # Radius-sharp pointwise and translation bounds on the mollifier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}


def kernelSlope := factor * (bounded_slope (smooth_bump.of_le (by simp)) compact_bump).choose
def kernelTop := factor * tail 1
def kernelL1 := 8 * volume.real (ball (0:Space) 1) * kernelSlope

theorem slope_pos : 0 < kernelSlope := mul_pos factor_pos
  (bounded_slope (smooth_bump.of_le (by simp)) compact_bump).choose_spec.1

theorem top_pos : 0 < kernelTop := mul_pos factor_pos (tail_pos 1)

theorem l1_pos : 0 < kernelL1 :=
  mul_pos (mul_pos (by norm_num)
    (ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne)) slope_pos

theorem density_cap (h : 0 < r) (x : Space) : density r x ≤ kernelTop/r^3 := by
  rw [kernelTop,mul_div_right_comm]
  exact density_upper h ⟨zero_lt_one,le_rfl⟩ (by simp)

theorem density_delta (h : 0 < r) (x z y : Space) :
    ‖density r (x-y) - density r (z-y)‖ ≤ kernelSlope/r^4 * ‖x-z‖ := by
  have a (u : Space) : density r u = factor / r^3 * bump (r⁻¹ • u) := by
    simp [density,bump,height,norm_smul,Real.norm_eq_abs,abs_of_pos h,div_eq_mul_inv,mul_comm]
  have d := (bounded_slope (smooth_bump.of_le (by simp)) compact_bump
    ).choose_spec.2 (r⁻¹ • (z-y)) (r⁻¹ • (x-y))
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le] at d
  rw [a,a,← mul_sub,norm_mul,Real.norm_of_nonneg (div_nonneg factor_pos.le (by positivity))]
  refine (mul_le_mul_of_nonneg_left d (div_nonneg factor_pos.le (by positivity))).trans_eq ?_
  unfold kernelSlope
  field_simp

theorem region_two (h : 0 < r) (e : ‖x-z‖ ≤ r) (b : y ∉ closedBall x (2*r)) :
    density r (x-y) = 0 ∧ density r (z-y) = 0 := by
  have d : 2*r < ‖x-y‖ := by simpa only [mem_closedBall,dist_comm y x,dist_eq_norm,not_le] using b
  have u := dist_triangle x z y
  simp only [dist_eq_norm] at u
  exact ⟨zero h (by linarith),zero h (by linarith)⟩


omit [CompleteSpace E] in
theorem mean_delta (h : 0 < r) (e : ‖x-z‖ ≤ r)
    (ix : Integrable (fun y => density r (x-y) • F y) volume)
    (iz : Integrable (fun y => density r (z-y) • F y) volume)
    (b : ∀ y ∈ closedBall x (2*r), ‖F y‖ ≤ K) :
    ‖mean r F x - mean r F z‖ ≤ kernelL1/r * ‖x-z‖ * K := by
  let f (y : Space) := density r (x-y) • F y - density r (z-y) • F y
  have a : ∀ y ∉ closedBall x (2*r), f y = 0 := by
    intro y hy
    obtain ⟨i,j⟩ := region_two h e hy
    simp [f,i,j]
  have j : ∀ᵐ y ∂volume.restrict (closedBall x (2*r)), ‖f y‖ ≤ kernelSlope/r^4 * ‖x-z‖ * K := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    unfold f
    rw [← sub_smul,norm_smul]
    exact mul_le_mul (density_delta h x z y) (b y hy) (norm_nonneg _)
      ((norm_nonneg _).trans (density_delta h x z y))
  have u := norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero a,
    volume.addHaar_real_closedBall x (show 0 ≤ 2*r by positivity),dimension] at u
  rw [mean,mean,← integral_sub ix iz]
  apply u.trans_eq
  unfold kernelL1
  field_simp
  ring

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
