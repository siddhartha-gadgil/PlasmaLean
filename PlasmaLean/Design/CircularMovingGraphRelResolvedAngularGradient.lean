/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDamping

/-! # Uniform derivative control for the inverse-cube angular multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {u v t s : ℝ} {p : Space}


theorem exp_absorb (r : ℝ) : r * Real.exp (-r) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem damp_deriv (u s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => Real.exp (-(u/r^3)*s))
      (3 * ((u/r^3)*s) * Real.exp (-(u/r^3)*s) / r) r := by
  have a := ((((hasDerivAt_const r u).div ((hasDerivAt_id' r).fun_pow 3)
    (by positivity)).neg).mul_const s).exp
  convert a using 1
  norm_num
  field_simp

theorem damp_space (hu : 0 ≤ u) (hs : 0 < s) {y : Space × Space} (hy : y.2 ≠ 0) :
    fderiv ℝ (fun z : Space × Space => damp u s z.2) y =
      (3 * ((u/‖y.2‖^3)*s) * Real.exp (-(u/‖y.2‖^3)*s) / ‖y.2‖) •
        fderiv ℝ (fun z : Space × Space => ‖z.2‖) y := by
  have d : DifferentiableAt ℝ (fun z : Space × Space => ‖z.2‖) y :=
    differentiableAt_snd.norm ℝ hy
  have e : (fun z : Space × Space => damp u s z.2) =ᶠ[𝓝 y]
      ((fun r : ℝ => Real.exp (-(u/r^3)*s)) ∘ fun z : Space × Space => ‖z.2‖) := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with z hz
    exact damp_eq hu hs hz
  exact e.fderiv_eq.trans ((damp_deriv u s (norm_pos_iff.mpr hy)).comp_hasFDerivAt y
    d.hasFDerivAt).fderiv

theorem damp_gradient (hu : 0 ≤ u) (hs : 0 < s) (y : Space × Space) :
    ‖y.2‖ * ‖fderiv ℝ (fun z : Space × Space => damp u s z.2) y‖ ≤ 3 := by
  by_cases hy : y.2 = 0
  · simp [hy]
  have z : 0 < ‖y.2‖ := norm_pos_iff.mpr hy
  have m : LipschitzWith 1 (fun z : Space × Space => ‖z.2‖) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]
    exact (dist_norm_norm_le ..).trans (le_max_right ..)
  rw [damp_space hu hs hy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (norm_fderiv_le_of_lipschitz ℝ m))
      z.le).trans ?_
  rw [mul_div_cancel₀ _ z.ne',mul_assoc,neg_mul]
  exact mul_le_of_le_one_right (by norm_num) (exp_absorb _)

theorem damp_gradient_zero (hu : 0 ≤ u) {y : Space × Space} (hy : y.2 ≠ 0) :
    Tendsto (fun s => fderiv ℝ (fun z : Space × Space => damp u s z.2) y)
      (𝓝[>] 0) (𝓝 0) := by
  let r := ‖y.2‖
  let F := fun s : ℝ => (3 * ((u/r^3)*s) * Real.exp (-(u/r^3)*s) / r) •
    fderiv ℝ (fun z : Space × Space => ‖z.2‖) y
  have c : Continuous F := by unfold F; fun_prop
  have h : F 0 = 0 := by simp [F]
  rw [← h]
  refine ((c.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (damp_space hu hs hy).symm

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
