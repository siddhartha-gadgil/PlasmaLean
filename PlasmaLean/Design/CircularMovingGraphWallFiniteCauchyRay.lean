/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyCommutator

/-! # Integrating a Cartesian derivative along one ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open scoped ENNReal

variable {f : Space → ℝ} (a : Fin 3) (x : Space)

theorem along (c : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • coordVec a)) (dx a f (x + t • coordVec a)) t := by
  have h : HasDerivAt (fun r : ℝ => x + r • coordVec a) (coordVec a) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (coordVec a)).const_add x
  exact ((c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)

theorem segment (c : ContDiff ℝ ∞ f) (r s : ℝ) :
    (∫ t : ℝ in r..s, dx a f (x + t • coordVec a)) =
      f (x + s • coordVec a) - f (x + r • coordVec a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => along a x c t)
    (((smooth_dx a c).continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))).intervalIntegrable _ _)

theorem away (k : HasCompactSupport f) :
    ∃ t ≥ (0:ℝ), f (x + t • coordVec a) = 0 := by
  obtain ⟨B,h⟩ := k.isCompact.isBounded.subset_closedBall x
  let t := |B|+1
  have p : 0 ≤ t := by unfold t; positivity
  refine ⟨t,p,image_eq_zero_of_notMem_tsupport ?_⟩
  intro q
  have y := mem_closedBall.mp (h q)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p] at y
  have e : ‖coordVec a‖ = 1 := by simp [coordVec]
  rw [e,mul_one] at y
  exact (show B < t by unfold t; linarith [le_abs_self B]).not_ge y

theorem ray (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ‖f x‖ₑ ≤ ∫⁻ t : ℝ, ‖dx a f (x + t • coordVec a)‖ₑ := by
  obtain ⟨s,p,h⟩ := away a x k
  have e := segment a x c 0 s
  rw [intervalIntegral.integral_of_le p,h,zero_smul,add_zero,zero_sub] at e
  rw [←eNorm_neg,←e]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono' Measure.restrict_le_self (le_refl _))


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
