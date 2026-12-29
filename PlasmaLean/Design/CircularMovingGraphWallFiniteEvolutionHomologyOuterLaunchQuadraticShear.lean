/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticBarrier

/-! # Rank-one freedom in the second launch condition -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {A E : Matrix} {n B Y Z T : Space} {β γ r s : ℝ}


/-- Freedom in the derivative of a prescribed boundary velocity, all of
which lies in the transverse column. -/
def adjust (A : Matrix) (n Y : Space) : Matrix :=
  A + InnerProductSpace.rankOne ℝ Y n

theorem adjust_apply (A : Matrix) (n Y Z : Space) :
    adjust A n Y Z = A Z + ⟪Z,n⟫ • Y := by
  change A Z + InnerProductSpace.rankOne ℝ Y n Z = _
  rw [InnerProductSpace.rankOne_apply,real_inner_comm]

def Agrees (A E : Matrix) (n : Space) := ∀ Z, ⟪Z,n⟫ = 0 → E Z = A Z

theorem adjust_agrees (A : Matrix) (n Y : Space) : Agrees A (adjust A n Y) n := by
  intro Z a
  rw [adjust_apply,a,zero_smul,add_zero]

theorem Agrees.exact (h : Agrees A E n) (a : ‖n‖ = 1) :
    E = adjust A n (E n - A n) := by
  ext1 Z
  have c := h (Z - ⟪Z,n⟫ • n) (by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a]
    ring)
  rw [map_sub,map_sub,map_smul,map_smul] at c
  rw [adjust_apply,smul_sub]
  rw [sub_eq_iff_eq_add.mp c]
  abel

theorem adjust_twice (A : Matrix) (n Y Z : Space) :
    adjust (adjust A n Y) n Z = adjust A n (Y+Z) := by
  ext1 x
  rw [adjust_apply,adjust_apply,adjust_apply,smul_add,add_assoc]

theorem rank_trace (n Y : Space) :
    tr (InnerProductSpace.rankOne ℝ Y n) = ⟪Y,n⟫ := by
  rw [tr,TauCeti.traceCLM_apply,InnerProductSpace.rankOne_def,real_inner_comm]
  exact LinearMap.trace_smulRight (innerSL ℝ n).toLinearMap Y

theorem adjust_trace (A : Matrix) (n Y : Space) :
    tr (adjust A n Y) = tr A + ⟪Y,n⟫ := by
  simp only [adjust,tr,map_add]
  rw [← rank_trace]

theorem rank_comp (A : Matrix) (n Y : Space) :
    A.comp (InnerProductSpace.rankOne ℝ Y n) =
      InnerProductSpace.rankOne ℝ (A Y) n := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply,InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,map_smul]

theorem adjust_square (A : Matrix) (n Y : Space) :
    squareTrace (adjust A n Y) = squareTrace A + 2 * ⟪A Y,n⟫ + ⟪Y,n⟫^2 := by
  let R := InnerProductSpace.rankOne ℝ Y n
  have e : (adjust A n Y).comp (adjust A n Y) =
      A.comp A + A.comp R + R.comp A + R.comp R := by
    ext1 z
    change A (A z + R z) + R (A z + R z) = A (A z) + A (R z) + R (A z) + R (R z)
    rw [map_add,map_add]
    abel
  rw [squareTrace,e,tr,map_add,map_add,map_add,trace_cycle R A]
  change squareTrace A + tr (A.comp R) + tr (A.comp R) + tr (R.comp R) = _
  unfold R
  rw [rank_comp,rank_comp,rank_trace,rank_trace,InnerProductSpace.rankOne_apply,
    real_inner_smul_left,real_inner_comm n Y]
  ring

theorem adjust_linear (b : ⟪B,n⟫ = 0) (A : Matrix) (Y : Space) (β γ : ℝ) :
    linear β γ B (adjust A n Y) =
      linear β γ B A - (‖B‖^2+β*γ) * ⟪Y,n⟫ := by
  rw [linear,linear,adjust_trace,adjust_agrees _ _ _ _ b]
  ring

theorem shear_curvature (b : ⟪B,n⟫ = 0) (c : ⟪Y,n⟫ = 0) (A : Matrix) (β γ : ℝ) :
    curvature β γ B (adjust A n Y) =
      curvature β γ B A + 2 * (‖B‖^2+β*γ) * ⟪A Y,n⟫ := by
  rw [curvature,curvature,adjust_trace,adjust_square,adjust_agrees _ _ _ _ b,c]
  ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
