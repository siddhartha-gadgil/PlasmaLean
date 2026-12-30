/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationJoin

/-! # The scalar Hessian and the vacuum equations in the collar -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

open GraphJet

theorem grad_reg_at {n : ℕ∞ω} (a : ContDiffAt ℝ (n+1) u x) :
    ContDiffAt ℝ n (gradient u) x :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (a.fderiv_right le_rfl)

theorem hessian (a : ContDiffAt ℝ 2 u x) (v w : Space) :
    ⟪fderiv ℝ (gradient u) x v,w⟫ = fderiv ℝ (fderiv ℝ u) x v w := by
  let A := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiffAt ℝ 1 (fderiv ℝ u) x := a.fderiv_right (by norm_num)
  change ⟪fderiv ℝ (A ∘ fderiv ℝ u) x v,w⟫ = _
  rw [fderiv_comp _ A.differentiableAt (d.differentiableAt one_ne_zero),A.fderiv]
  change ⟪(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (fderiv ℝ u) x v),w⟫ = _
  exact InnerProductSpace.toDual_symm_apply

theorem grad_closed (a : ContDiffAt ℝ 2 u x) : fieldCurl (gradient u) x = 0 := by
  apply QSLinear.curlOp_eq_zero_of_symm
  intro v w
  rw [real_inner_comm _ v,hessian a,hessian a,a.isSymmSndFDerivAt (by norm_num) v w]

theorem lap_jet (a : ContDiffAt ℝ 2 u x) (p : lap u x = 0) :
    VacuumJet (gradient u) x :=
  ⟨grad_reg_at (a.of_le (by norm_num)),grad_closed a,p⟩

theorem grad_inj (h : gradient u x = gradient v x) :
    fderiv ℝ u x = fderiv ℝ v x :=
  ContinuousLinearMap.ext fun w => by rw [← inner_gradient_left,h,inner_gradient_left]

theorem hessian_inj (a : ContDiffAt ℝ 2 u x) (b : ContDiffAt ℝ 2 v x)
    (h : fderiv ℝ (gradient u) x = fderiv ℝ (gradient v) x) :
    fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ v) x := by
  ext1 t; ext1 w
  rw [← hessian a,h,hessian b]

theorem side_curl {Y : Space → Space} (c : ContDiff ℝ 1 B)
    (a : ContDiff ℝ 1 Y) (h : fieldCurl B x = 0) (q : fieldCurl Y x = 0) :
    fieldCurl (B+Y) x = 0 := by
  rw [fieldCurl,fderiv_add (c.differentiable one_ne_zero x) (a.differentiable one_ne_zero x)]
  apply QSLinear.curlOp_eq_zero_of_symm
  intro v w
  change ⟪fderiv ℝ B x v + fderiv ℝ Y x v,w⟫ = ⟪v,fderiv ℝ B x w + fderiv ℝ Y x w⟫
  rw [real_inner_comm _ v,inner_add_left,inner_add_left,
    inner_apply_symm_of_curlOp_eq_zero h,inner_apply_symm_of_curlOp_eq_zero q]

theorem side_div {Y : Space → Space} (c : ContDiff ℝ 1 B)
    (a : ContDiff ℝ 1 Y) (x : Space) :
    fieldDiv (B+Y) x = fieldDiv B x + fieldDiv Y x := by
  rw [trace_eq,trace_eq,trace_eq,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    fderiv_add (c.differentiable one_ne_zero x) (a.differentiable one_ne_zero x),map_add]

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
