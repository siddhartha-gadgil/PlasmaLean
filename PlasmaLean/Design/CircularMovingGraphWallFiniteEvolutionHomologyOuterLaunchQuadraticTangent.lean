/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticPressure

/-! # Cancellation of arbitrary transverse shear in the affine pressure jet -/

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

variable {R : ℝ → Space ≃ₜ Space} {V : Space → Space} {x : Space} {Ω : Set Space}


variable {A : Matrix} {n B : Space} {k h : ℝ}

/-- Only a tangential datum, with no prescription on the normal column. -/
def ScalarPlane (A : Matrix) (n : Space) (k : ℝ) :=
  ∀ z : Space, ⟪z,n⟫ = 0 → A z = k • z

theorem ScalarPlane.trace (c : ScalarPlane A n k) (a : ‖n‖ = 1) :
    tr A = 2*k + ⟪A n,n⟫ := by
  have l : divOp (A - k • ContinuousLinearMap.id ℝ Space) =
      ⟪(A - k • ContinuousLinearMap.id ℝ Space) n,n⟫ :=
    transverse_trace a (fun z e => sub_eq_zero.mpr (c z e))
  rw [← trace_eq_div,map_sub,map_smul,trace_eq_div (ContinuousLinearMap.id ℝ Space)] at l
  change tr A - k * divOp (ContinuousLinearMap.id ℝ Space) = ⟪A n - k • n,n⟫ at l
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a,
    show divOp (ContinuousLinearMap.id ℝ Space) = 3 by simp [divOp] ] at l
  linarith

theorem ScalarPlane.normal (c : ScalarPlane A n k) (a : ‖n‖ = 1) (x : Space) :
    ⟪A x,n⟫ = ⟪x,n⟫ * ⟪A n,n⟫ := by
  have h : ⟪x - ⟪x,n⟫ • n,n⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a]
    ring
  have j : ⟪A (x - ⟪x,n⟫ • n),n⟫ = 0 := by
    rw [c _ h,real_inner_smul_left,h,mul_zero]
  rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,sub_eq_zero] at j
  exact j

theorem ScalarPlane.square (c : ScalarPlane A n k) (a : ‖n‖ = 1) :
    squareTrace A = 2*k^2 + ⟪A n,n⟫^2 := by
  have i : ScalarPlane (A.comp A) n (k^2) := by
    intro z e
    rw [ContinuousLinearMap.comp_apply,c _ e,map_smul,c _ e,smul_smul,sq]
  rw [squareTrace,i.trace a,ContinuousLinearMap.comp_apply,c.normal a,sq ⟪A n,n⟫]

def affineRate (β γ : ℝ) (B : Space) (k h : ℝ) :=
  -(‖B‖^2*(k+h) + β*γ*(2*k+h))

def affineBend (β γ : ℝ) (B : Space) (k h : ℝ) :=
  ‖B‖^2*(k^2+h^2+2*(k+h)^2) + β*γ*(2*k^2+h^2+γ*(2*k+h)^2)

theorem ScalarPlane.rate (c : ScalarPlane A n k) (a : ‖n‖ = 1) (e : ⟪B,n⟫ = 0)
    (β γ : ℝ) : linear β γ B A = affineRate β γ B k ⟪A n,n⟫ := by
  rw [linear,c.trace a,c _ e,real_inner_smul_right,real_inner_self_eq_norm_sq,affineRate]
  ring

theorem ScalarPlane.bend (c : ScalarPlane A n k) (a : ‖n‖ = 1) (e : ⟪B,n⟫ = 0)
    (β γ : ℝ) : curvature β γ B A = affineBend β γ B k ⟪A n,n⟫ := by
  rw [curvature,c.trace a,c.square a,c _ e,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,affineBend]
  ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
