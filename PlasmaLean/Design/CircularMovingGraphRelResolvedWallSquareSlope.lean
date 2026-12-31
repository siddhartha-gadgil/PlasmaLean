/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareLift

/-! # Price of the differentiated spatial cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {κ d : ℝ} {S : Set Space}

def firstLift (d : ℝ) := 6 * (firstPrice / d)
def secondLift (d : ℝ) := 6 * (secondPrice / d ^ 2) + 18 * (firstPrice / d) ^ 2

theorem firstLift_nonneg (hd : 0 < d) : 0 ≤ firstLift d :=
  mul_nonneg (by norm_num) (first_nonneg hd)

theorem secondLift_nonneg (d : ℝ) : 0 ≤ secondLift d :=
  add_nonneg (mul_nonneg (by norm_num) (second_nonneg _)) (by positivity)

theorem slope_bound (k : κ ∈ Icc (0 : ℝ) 1) (e : χ x ∈ Icc (0 : ℝ) 1) :
    ‖slope κ χ x‖ ≤ 6 * χ x ^ 2 := by
  obtain ⟨m, t⟩ := k
  obtain ⟨a, b⟩ := e
  unfold slope
  rw [Real.norm_of_nonneg (by positivity)]
  have h : χ x ^ 3 ≤ χ x ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) b
  exact mul_le_mul (by linarith) h (by positivity) (by norm_num)

theorem lift_first (s : ContDiff ℝ ∞ χ) (g : Localized χ S d)
    (k : κ ∈ Icc (0 : ℝ) 1) (e : χ x ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (liftCut κ χ) x‖ ≤ firstLift d * χ x ^ 2 := by
  rw [lift_deriv s, norm_smul]
  exact (mul_le_mul (slope_bound k e) (g.grad x) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold firstLift; ring)

theorem lift_second (s : ContDiff ℝ ∞ χ) (g : Localized χ S d)
    (k : κ ∈ Icc (0 : ℝ) 1) (e : χ x ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fderiv ℝ (liftCut κ χ)) x‖ ≤ secondLift d * χ x ^ 2 := by
  have p := k.1
  have h : ‖fderiv ℝ (slope κ χ) x‖ ≤ 18 * χ x ^ 2 * (firstPrice / d) := by
    rw [slope_deriv s, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [k.2]) (sq_nonneg _))
      (g.grad x) (norm_nonneg _) (by positivity)
  have v : ‖(fderiv ℝ (slope κ χ) x).smulRight (fderiv ℝ χ x)‖ ≤
      ‖fderiv ℝ (slope κ χ) x‖ * ‖fderiv ℝ χ x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ (slope κ χ) x).le_opNorm w) (norm_nonneg _)
  rw [lift_hessian s]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  refine (add_le_add (mul_le_mul (slope_bound k e) (g.hess x) (norm_nonneg _)
    (by positivity)) (v.trans
      (mul_le_mul h (g.grad x) (norm_nonneg _) ((norm_nonneg _).trans h)))).trans_eq ?_
  unfold secondLift
  ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
