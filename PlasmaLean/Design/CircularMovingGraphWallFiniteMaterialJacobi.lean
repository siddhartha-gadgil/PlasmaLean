/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterial

/-! # Jacobi's formula and the spatial velocity gradient -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

def spatialVelocity (R : ℝ → Space ≃ₜ Space) (t : ℝ) : Space → Space :=
  velocity R t ∘ (R t).symm

def spatialAcceleration (R : ℝ → Space ≃ₜ Space) (t : ℝ) : Space → Space :=
  acceleration R t ∘ (R t).symm

theorem trace_eq_div (A : Space →L[ℝ] Space) :
    TauCeti.traceCLM ℝ Space A = divOp A := by
  rw [TauCeti.traceCLM_apply,LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [divOp,Matrix.trace,LinearMap.toMatrix_apply]

theorem trace_cycle (A B : Space →L[ℝ] Space) :
    TauCeti.traceCLM ℝ Space (A.comp B) = TauCeti.traceCLM ℝ Space (B.comp A) := by
  rw [TauCeti.traceCLM_apply,TauCeti.traceCLM_apply]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap B.toLinearMap

theorem invertible {x : Space} (j : 0 < J R t x) : (F R t x).IsInvertible :=
  ⟨(LinearMap.equivOfDetNeZero (F R t x).toLinearMap j.ne').toContinuousLinearEquiv,rfl⟩

variable (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2)) {x : Space}
include c

/-- Jacobi's formula in material coordinates. -/
theorem Jdot_eq (j : 0 < J R t x) :
    Jdot R t x = J R t x * TauCeti.traceCLM ℝ Space
      ((F R t x).inverse.comp (Fdot R t x)) := by
  have h : (F R t x).comp (F R t x).inverse = 1 := (invertible j).self_comp_inverse
  have q := (ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one h).comp_hasDerivAt
    t (rate_F c t x)
  exact (rate_J c t x).unique q

theorem inverse_gradient (j : 0 < J R t x) :
    HasFDerivAt (R t).symm (F R t x).inverse (R t x) := by
  obtain ⟨L,e⟩ := invertible j
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have q : HasFDerivAt (R t) (L : Space →L[ℝ] Space) ((R t).symm (R t x)) := by
    rw [e,(R t).symm_apply_apply]
    exact (ct.differentiable (by norm_num) x).hasFDerivAt
  rw [← e,ContinuousLinearMap.inverse_equiv]
  exact HasFDerivAt.of_local_left_inverse (R t).symm.continuous.continuousAt q
    (Eventually.of_forall (R t).apply_symm_apply)

theorem spatial_gradient (j : 0 < J R t x) :
    fderiv ℝ (spatialVelocity R t) (R t x) = (Fdot R t x).comp (F R t x).inverse := by
  have v : ContDiff ℝ 1 (velocity R t) :=
    (smooth_velocity c).comp (contDiff_const.prodMk contDiff_id)
  have q := ((v.differentiable one_ne_zero _).hasFDerivAt.comp
    (R t x) (inverse_gradient c j)).fderiv
  rw [(R t).symm_apply_apply,← Fdot_eq c] at q
  exact q

theorem Jdot_div (j : 0 < J R t x) :
    Jdot R t x = J R t x * fieldDiv (spatialVelocity R t) (R t x) := by
  rw [Jdot_eq c j,trace_cycle,trace_eq_div,fieldDiv,spatial_gradient c j]

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
