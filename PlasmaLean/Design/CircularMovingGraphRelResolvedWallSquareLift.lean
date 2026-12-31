/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoGate

/-! # A quartic spatial test for a quadratic contact bound -/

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

/-- Take the fourth power so that both derivatives cost at most a
constant times the square root of the original test raised to that power.
The factor accounts for the relative error assigned to the entry side. -/
def liftCut (κ : ℝ) (χ : Space → ℝ) (x : Space) := (1 + κ / 2) * χ x ^ 4

theorem lift_smooth (s : ContDiff ℝ ∞ χ) (κ : ℝ) : ContDiff ℝ ∞ (liftCut κ χ) :=
  contDiff_const.mul (s.pow 4)

def slope (κ : ℝ) (χ : Space → ℝ) (x : Space) := ((1 + κ / 2) * 4) * χ x ^ 3

theorem lift_deriv (s : ContDiff ℝ ∞ χ) (κ : ℝ) :
    fderiv ℝ (liftCut κ χ) = fun x => slope κ χ x • fderiv ℝ χ x := by
  funext x
  have j := s.differentiable (by simp) x
  unfold liftCut
  rw [fderiv_const_mul (j.fun_pow 4), fderiv_fun_pow 4 j]
  simp only [slope, nsmul_eq_mul, smul_smul]
  congr 1
  norm_num
  ring

theorem slope_deriv (s : ContDiff ℝ ∞ χ) (κ : ℝ) (x : Space) :
    fderiv ℝ (slope κ χ) x = (((1 + κ / 2) * 4) * 3 * χ x ^ 2) • fderiv ℝ χ x := by
  have j := s.differentiable (by simp) x
  unfold slope
  rw [fderiv_const_mul (j.fun_pow 3), fderiv_fun_pow 3 j]
  simp only [nsmul_eq_mul, smul_smul]
  congr 1
  norm_num
  ring

theorem lift_hessian (s : ContDiff ℝ ∞ χ) (κ : ℝ) (x : Space) :
    fderiv ℝ (fderiv ℝ (liftCut κ χ)) x =
      slope κ χ x • fderiv ℝ (fderiv ℝ χ) x +
      (fderiv ℝ (slope κ χ) x).smulRight (fderiv ℝ χ x) := by
  have h : DifferentiableAt ℝ (slope κ χ) x :=
    ((s.differentiable (by simp) x).fun_pow 3).const_mul _
  have k : ContDiff ℝ 1 (fderiv ℝ χ) := s.fderiv_right (by simp)
  rw [lift_deriv s, fderiv_fun_smul h (k.differentiable one_ne_zero x)]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
