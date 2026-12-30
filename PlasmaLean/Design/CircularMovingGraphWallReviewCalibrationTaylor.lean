/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationIdentity

/-! # Uniform second-order estimates on a compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

section Taylor
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E} {f : E → G}

/-- A compact C² comparison, uniform in the direction of displacement. -/
theorem uniform_second (cp : IsCompact K) (c : ContDiff ℝ 2 f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ∀ y : E, ‖y - x‖ ≤ 1 →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ R * ‖y - x‖ ^ 2 := by
  obtain ⟨r,kr⟩ := cp.isBounded.subset_closedBall 0
  have d : ContDiff ℝ 1 (fderiv ℝ f) := c.fderiv_right (by norm_num)
  obtain ⟨R,b⟩ := (isCompact_closedBall (0:E) (r+1)).exists_bound_of_continuousOn
    (d.continuous_fderiv one_ne_zero).continuousOn
  let L := max R 0
  have pl : 0 ≤ L := le_max_right _ _
  refine ⟨L,pl,?_⟩
  intro x hx y xy
  have e (z : E) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖y-x‖ := by
    have a : x ∈ closedBall (0:E) (r+1) :=
      closedBall_subset_closedBall (by linarith : r ≤ r+1) (kr hx)
    have k : z ∈ closedBall (0:E) (r+1) :=
      mem_closedBall.mpr ((dist_triangle z x 0).trans (by
        linarith [mem_closedBall.mp hz,mem_closedBall.mp (kr hx)]))
    apply le_trans ((convex_closedBall (0:E) (r+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => d.differentiable one_ne_zero u)
      (fun u hu => (b u hu).trans (le_max_left R 0)) a k)
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using mem_closedBall.mp hz) pl
  have q (z : E) (hz : z ∈ closedBall x ‖y-x‖) :
      HasFDerivWithinAt (fun z => f z - fderiv ℝ f x z)
        (fderiv ℝ f z - fderiv ℝ f x) (closedBall x ‖y-x‖) z :=
    ((c.differentiable (by norm_num) z).hasFDerivAt.sub
      (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have m := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    q e (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm y x).le)
  rw [map_sub,show f y - f x - (fderiv ℝ f x y - fderiv ℝ f x x) =
      f y - fderiv ℝ f x y - (f x - fderiv ℝ f x x) by abel]
  exact m.trans_eq (by ring)
end Taylor

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
