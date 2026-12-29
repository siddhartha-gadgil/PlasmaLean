/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCoercive

/-! # Cofactor of an arbitrary transverse derivative for affine surface labels -/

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

namespace Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


theorem det_rank_one {A : Space →L[ℝ] Space} {n y : Space}
    (h : ∀ z, A z = r • z + ⟪z,n⟫ • y) :
    A.det = r^2 * (r + ⟪y,n⟫) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,h,PiLp.inner_apply,Fin.sum_univ_three]
  ring

/-- The transverse column can shear arbitrarily. The cofactor acting
on the normal is determined by the two tangential columns alone. -/
theorem area_normal {A : Space →L[ℝ] Space} {n : Space}
    (i : A.IsInvertible) (u : ‖n‖ = 1) (h : ∀ z, ⟪z,n⟫ = 0 → A z = r • z) :
    A.det • A.inverse.adjoint n = r^2 • n := by
  let y := A n - r • n
  have a (z) : A z = r • z + ⟪z,n⟫ • y := by
    have j := h (z - ⟪z,n⟫ • n) (by
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,u]
      ring)
    rw [map_sub,map_smul,smul_sub] at j
    rw [sub_eq_iff_eq_add.mp j]
    unfold y
    module
  apply ext_inner_left ℝ
  intro x
  rw [real_inner_smul_right,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    det_rank_one a]
  have b := a (A.inverse x)
  have e : A (A.inverse x) = x :=
    congrArg (fun L : Space →L[ℝ] Space => L x) i.self_comp_inverse
  rw [e] at b
  have k := congrArg (fun z => ⟪z,n⟫) b
  change ⟪x,n⟫ = ⟪r • A.inverse x + ⟪A.inverse x,n⟫ • y,n⟫ at k
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at k
  rw [k]
  ring

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
