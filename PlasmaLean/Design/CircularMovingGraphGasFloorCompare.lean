/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorMoment

/-! # A uniform comparison for all mean velocities via a translated ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

open Metric

variable {F c R b β U D : ℝ} {f M : Space → ℝ}

/-- The weighted error on a velocity ball, including the omitted reference tail. -/
def floorLoss (R : ℝ) (f M : Space → ℝ) (v : Space) : ℝ :=
  (1+‖v‖^2)*|(closedBall 0 R).indicator f v - M v|

theorem AngularSlice.loss (a : AngularSlice F f) (i : Integrable (fun v => (1+‖v‖^2)*M v))
    (R : ℝ) : Integrable (floorLoss R f M) := by
  have e (v : Space) : floorLoss R f M v =
      |(closedBall 0 R).indicator (fun v => (1+‖v‖^2)*f v) v - (1+‖v‖^2)*M v| := by
    rw [floorLoss,indicator_mul_right,← mul_sub,abs_mul,
      abs_of_nonneg (show 0 ≤ 1+‖v‖^2 by positivity)]
  rw [show floorLoss R f M = _ from funext e]
  exact ((a.weight.indicator measurableSet_closedBall).sub i).abs

theorem AngularSlice.number (a : AngularSlice F f) (i : Integrable (fun v => (1+‖v‖^2)*M v))
    (j : Integrable M) (R : ℝ) :
    (∫ v, M v) - (∫ v, floorLoss R f M v) ≤ ∫ v, f v := by
  rw [← integral_sub j (a.loss i R)]
  refine integral_mono_ae (j.sub (a.loss i R)) a.mass ?_
  filter_upwards [a.cap] with v hv
  have e : (closedBall 0 R).indicator f v ≤ f v :=
    indicator_le_self' (fun _ _ => hv.1) v
  change M v - floorLoss R f M v ≤ f v
  unfold floorLoss
  nlinarith [neg_le_abs ((closedBall 0 R).indicator f v - M v),
    mul_nonneg (sq_nonneg ‖v‖) (abs_nonneg ((closedBall 0 R).indicator f v - M v))]

private theorem tail_bound (pc : 0 ≤ c) (pu : 0 ≤ U) (pd : 0 ≤ D)
    (hr : U + Real.sqrt c ≤ R) (large : c*F ≤ D*(1+U^2)) (u v : Space)
    (hv : 0 ≤ f v ∧ f v ≤ F) :
    centerDefect c u ((closedBall 0 R).indicator f) v ≤ centerDefect c u f v +
      (closedBall u (Real.sqrt c)).indicator (fun _ => D*(1+‖u‖^2)) v := by
  have h : 0 ≤ (closedBall u (Real.sqrt c)).indicator (fun _ => D*(1+‖u‖^2)) v :=
    indicator_nonneg (fun _ _ => by positivity) _
  unfold centerDefect
  by_cases b : v ∈ closedBall (0 : Space) R
  · rw [indicator_of_mem b]
    exact le_add_of_nonneg_right h
  rw [indicator_of_notMem b,mul_zero]
  by_cases t : v ∈ closedBall u (Real.sqrt c)
  · rw [indicator_of_mem t]
    have hu : U ≤ ‖u‖ := by
      rw [mem_closedBall,dist_zero_right] at b
      rw [mem_closedBall,dist_eq_norm] at t
      linarith [norm_sub_norm_le v u]
    have g := mul_le_mul_of_nonneg_left (add_le_add_right (pow_le_pow_left₀ pu hu 2) 1) pd
    nlinarith [mul_nonneg (sq_nonneg ‖v-u‖) hv.1, mul_le_mul_of_nonneg_left hv.2 pc]
  · rw [mem_closedBall,dist_eq_norm] at t
    apply add_nonneg _ h
    apply mul_nonneg _ hv.1
    nlinarith [Real.sq_sqrt pc,Real.sqrt_nonneg c]

/-- The negative tail is confined to a ball of fixed volume about the trial mean.
Its normalized cost is small for large means and zero for small ones. -/
theorem AngularSlice.compare (a : AngularSlice F f) (m : AngularSlice b M)
    (pc : 0 ≤ c) (pu : 0 ≤ U) (pd : 0 ≤ D)
    (hr : U + Real.sqrt c ≤ R) (large : c*F ≤ D*(1+U^2)) (u : Space) :
    (∫ v, centerDefect c u M v) ≤ (∫ v, centerDefect c u f v) +
      volume.real (closedBall (0 : Space) (Real.sqrt c)) * (D*(1+‖u‖^2)) +
      (2+c)*(1+‖u‖^2)*(∫ v, floorLoss R f M v) := by
  let g := (closedBall u (Real.sqrt c)).indicator (fun _ => D*(1+‖u‖^2))
  have ig : Integrable g := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)
  have eg : ∫ v, g v = volume.real (closedBall (0 : Space) (Real.sqrt c)) * (D*(1+‖u‖^2)) := by
    rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,
      Measure.addHaar_real_closedBall_center]
  have j := a.defect pc u
  have l := (a.loss m.weight R).const_mul ((2+c)*(1+‖u‖^2))
  rw [← eg,← integral_add j ig,← integral_const_mul,← integral_add _ l]
  · refine integral_mono_ae (m.defect pc u) ((j.add ig).add l) ?_
    filter_upwards [a.cap] with v hv
    have t := tail_bound pc pu pd hr large u v hv
    apply le_trans _ (add_le_add_left t _)
    apply sub_le_iff_le_add'.mp
    dsimp only [centerDefect,floorLoss]
    rw [← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_sub_comm (M v),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (defect_bound pc u v) (abs_nonneg _)
  · exact j.add ig

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
