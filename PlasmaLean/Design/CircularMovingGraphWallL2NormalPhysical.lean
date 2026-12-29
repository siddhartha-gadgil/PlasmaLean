/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2NormalLoad
public import PlasmaLean.Design.CircularMovingGraphWallL2ProjectedControl
public import PlasmaLean.Design.CircularMovingGraphWallL2TangentNearby

/-! # The normal part of each trace makes zero contribution to the load -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

theorem normal_physical
    (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (cp : IsCompact (closure U)) (h : Square f)
    (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (a : ContDiff ℝ 1 (X ∘ movedPoint Ψ i))
    (t : ∀ T, ClosedTest (closure U) T → (∀ q, T (o.toTestFace.map q) = 0) →
      (i.loadWork f (pullDensity i Ψ X) T)^2 ≤ E * ∫ x in U, ‖T x‖^2) :
    ∀ᵐ q ∂cellMeasure, f q * ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by
  filter_upwards [Thin.normal_zero off cp h (piola_smooth i c iv a).continuous t] with q x
  by_cases z : f q = 0
  · rw [z,zero_mul]
  have s := (mul_eq_zero.mp x).resolve_left z
  rw [piolaTrace,real_inner_smul_left,Function.comp_apply] at s
  have w := (mul_eq_zero.mp s).resolve_left (jacobian_pos i c iv q).ne'
  rw [movedNormal,real_inner_smul_right,conormal,ContinuousLinearMap.adjoint_inner_right]
  rw [w,mul_zero,mul_zero]

theorem replace_load
    (h : ∀ᵐ q ∂cellMeasure, f q * ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (T : Space → Space) :
    i.loadWork f (pullDensity i Ψ (projected i Ψ X)) T =
      i.loadWork f (pullDensity i Ψ X) T := by
  apply integral_congr_ae
  filter_upwards [h] with q eq
  rcases mul_eq_zero.mp eq with t|t
  · rw [t,zero_mul,zero_mul]
  rw [pullDensity,piolaTrace,Function.comp_apply,projected_apply,t,zero_smul,sub_zero]
  rfl

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
