/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularStrong

/-! # The smooth positive-time extension through zero momentum -/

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


/-- For positive time and nonzero angular rate, use the flat extension at
zero momentum. Every piece affected by this convention vanishes there. -/
def damp (u s : ℝ) (p : Space) :=
  if u = 0 then 1 else expNegInvGlue (‖p‖^3 / (u*s))

theorem damp_zero (s : ℝ) (p : Space) : damp 0 s p = 1 := by simp [damp]

theorem damp_eq (hu : 0 ≤ u) (hs : 0 < s) (hp : p ≠ 0) :
    damp u s p = Real.exp (-(u/‖p‖^3)*s) := by
  rcases hu.eq_or_lt with h|h
  · simp [← h,damp]
  have a : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [damp,ite_eq_right h.ne',expNegInvGlue,ite_eq_right (not_le.mpr (by positivity))]
  congr 1
  field_simp

theorem damp_bound (hu : 0 ≤ u) (hs : 0 < s) (p : Space) : |damp u s p| ≤ 1 := by
  by_cases hp : p = 0
  · rcases hu.eq_or_lt with h|h
    · simp [← h,damp]
    · simp [hp,damp,h.ne']
  rw [damp_eq hu hs hp]
  exact exp_decay (by positivity) hs.le

theorem cubed_norm : ContDiff ℝ 1 (fun p : Space => ‖p‖^3) := by
  simpa only [Real.rpow_natCast] using
    contDiff_norm_rpow (E:=Space) (p:=((3:ℕ):ℝ)) (by norm_num)

theorem damp_joint (u : ℝ) (hs : 0 < s) (p : Space) :
    ContDiffAt ℝ 1 (fun y : ℝ × Space => damp u y.1 y.2) (s,p) := by
  by_cases h : u = 0
  · simp only [h,damp_zero]
    exact contDiffAt_const
  simp only [damp,ite_eq_right h]
  exact (expNegInvGlue.contDiff (n:=1)).contDiffAt.comp _ <|
    (cubed_norm.comp contDiff_snd).contDiffAt.div (contDiffAt_const.mul contDiffAt_fst)
      (mul_ne_zero h hs.ne')

theorem damp_smooth (u s : ℝ) : ContDiff ℝ 1 (damp u s) := by
  by_cases h : u = 0
  · simp only [h,show damp 0 s = fun _ => 1 from funext (damp_zero s)]
    exact contDiff_const
  unfold damp
  simp only [ite_eq_right h]
  exact (expNegInvGlue.contDiff (n:=1)).comp (cubed_norm.div_const (u*s))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
