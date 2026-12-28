/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFinitePrediction

/-! # Quadratic control of the measured field after finite displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D W : Set Space}
    {Φ : Space ≃ₜ Space} {p γ h K : ℝ}

theorem Bounds.linear_bound (b : Bounds V B p h K x) (w : Chart W V Φ)
    (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (div : fieldDiv B x = 0) (U : Space → Space)
    (ph : 0 ≤ h) (l : h ≤ 1) (k : 0 ≤ K) :
    pathJac V 1 x * ‖pushField Φ (B+U) (Φ x) - prediction Φ V B (Φ x)‖ ≤
      2*‖response V B U x‖ + (2+K)*K*h^2 := by
  have m : ‖U x‖ ≤ ‖response V B U x‖ + K*h := by
    have r := norm_sub_le (response V B U x) (GraphMetric.frozen V B x)
    rw [response,Pi.add_apply,add_sub_cancel_right] at r
    exact r.trans (add_le_add le_rfl b.frozen)
  have t := ((fderiv ℝ V x).le_of_opNorm_le b.grad (U x)).trans
    (mul_le_mul_of_nonneg_left m ph)
  have a : ‖(pathJac V 1 x-1) • fderiv ℝ B x (V x)‖ ≤ K*h*(K*h) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul b.jac b.adv (norm_nonneg _) (by positivity)
  rw [← Real.norm_of_nonneg (w.pos x).le,← norm_smul,prediction_diff w dv db div]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl t)) b.quad)) a).trans ?_
  linarith only [mul_le_mul_of_nonneg_right l (norm_nonneg (response V B U x))]

private theorem square {J y z : ℝ} (a : 1/2 ≤ J) (p : 0 ≤ y) (k : 0 ≤ K) (b : 0 ≤ h)
    (tiny : 2*(2+K)*h ≤ 1/4) (j : J*y ≤ 2*z + (2+K)*K*h^2) :
    J*y^2 ≤ 16*z^2 + cubic K*h^3 := by
  have m := mul_le_mul_of_nonneg_right (show (2+K)*h ≤ 1 from by linarith only [tiny])
    (show 0 ≤ (2+K)*K^2*h^3 by positivity)
  have jp : 0 ≤ J := by linarith
  have e := mul_le_mul_of_nonneg_right a (mul_nonneg jp (sq_nonneg y))
  have u := pow_le_pow_left₀ (mul_nonneg jp p) j 2
  unfold cubic
  linarith only [e,u,m,sq_nonneg (2*z-(2+K)*K*h^2),
    show 0 ≤ (2+K)*K^2*h^3 by positivity,show 0 ≤ K*h^3 by positivity]

theorem Bounds.measured (b : Bounds V B p h K x) (w : Chart W V Φ)
    (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (div : fieldDiv B x = 0) (U : Space → Space)
    (ph : 0 ≤ h) (l : h ≤ 1) (k : 0 ≤ K) (tiny : 2*(2+K)*h ≤ 1/4) :
    pathJac V 1 x * ‖pushField Φ (B+U) (Φ x) - prediction Φ V B (Φ x)‖^2 ≤
      16*‖response V B U x‖^2 + cubic K*h^3 :=
  square (b.small_det ph tiny).1 (norm_nonneg _) k ph tiny (b.linear_bound w dv db div U ph l k)

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
