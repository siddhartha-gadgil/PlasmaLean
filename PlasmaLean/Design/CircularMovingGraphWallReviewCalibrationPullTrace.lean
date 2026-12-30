/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationReach

/-! # Closed high-order lift obtained by pulling back the tangential one-form -/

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

def pullTrace (B X : Space → Space) (x : Space) :=
  (fderiv ℝ X x).adjoint (B (X x))

theorem pair {Y : Space → Space} (c : ContDiffAt ℝ 2 X x)
    (h : ContDiffAt ℝ 1 Y (X x)) (u v : Space) :
    ⟪fderiv ℝ (fun z => (fderiv ℝ X z).adjoint (Y (X z))) x u,v⟫ =
      ⟪Y (X x),fderiv ℝ (fderiv ℝ X) x u v⟫ +
      ⟪fderiv ℝ Y (X x) (fderiv ℝ X x u),fderiv ℝ X x v⟫ := by
  let P := fun z => (fderiv ℝ X z).adjoint (Y (X z))
  have a : ContDiffAt ℝ 1 (fderiv ℝ X) x := c.fderiv_right (by norm_num)
  have adj : ContDiffAt ℝ 1 (fun x => (fderiv ℝ X x).adjoint) x :=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).contDiff.contDiffAt.comp x a
  have b := h.comp x ((c.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
  have i : ContDiffAt ℝ 1 P x :=
    adj.clm_apply b
  have e : (fun z => ⟪P z,v⟫) = fun z => ⟪(Y ∘ X) z,fderiv ℝ X z v⟫ := by
    funext z
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have eq := congrArg (fun f : Space → ℝ => fderiv ℝ f x u) e
  have j : DifferentiableAt ℝ (fun z => fderiv ℝ X z v) x :=
    (a.differentiableAt one_ne_zero).clm_apply (differentiableAt_const v)
  rw [fderiv_inner_apply ℝ (i.differentiableAt one_ne_zero) (differentiableAt_const v),
    fderiv_inner_apply ℝ (b.differentiableAt one_ne_zero) j,
    fderiv_clm_apply (a.differentiableAt one_ne_zero) (differentiableAt_const v),
    fderiv_comp x (h.differentiableAt one_ne_zero) (c.differentiableAt (by norm_num))] at eq
  simpa [P] using eq

theorem pull_closed (c : ContDiffAt ℝ 2 X x) (h : ContDiffAt ℝ 1 B (X x))
    (z : fieldCurl B (X x) = 0) : fieldCurl (pullTrace B X) x = 0 := by
  unfold pullTrace
  apply QSLinear.curlOp_eq_zero_of_symm
  intro u v
  rw [real_inner_comm _ u,pair c h,pair c h,
    c.isSymmSndFDerivAt (by norm_num) u v,inner_apply_symm_of_curlOp_eq_zero z _ _]

theorem Retraction.pull (a : Retraction U B X d x) :
    pullTrace B X x = B x ∧ ContDiffAt ℝ 13 (pullTrace B X) x := by
  constructor
  · apply ext_inner_right ℝ
    intro v
    rw [pullTrace,ContinuousLinearMap.adjoint_inner_left,a.plane,a.on,inner_sub_right,
      real_inner_smul_right,a.tangent,mul_zero,sub_zero]
  have c : ContDiffAt ℝ 13 (fderiv ℝ X) x := a.c.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).contDiff.contDiffAt.comp x
    c).clm_apply (a.t.of_le (by norm_num))

theorem Retraction.closed (a : Retraction U B X d x)
    (h : ∀ y ∈ U, ContDiffAt ℝ 1 B y ∧ fieldCurl B y = 0) :
    ∀ᶠ y in 𝓝 x, fieldCurl (pullTrace B X) y = 0 := by
  filter_upwards [a.c.eventually (by simp),a.onto] with y cy hy
  exact pull_closed (cy.of_le (by norm_num)) (h _ hy).1 (h _ hy).2

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
