/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.NoetherLagrangian
public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import PlasmaLean.Design.CircularMovingGraphWallWeight

/-! # The second-order Jacobian flux and the transpose transport field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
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
variable {B V : Space → Space} {x : Space}

/-- Second derivative of the Jacobian of the straight material path. -/
def jacSecond (V : Space → Space) (x : Space) : ℝ :=
  fieldDiv V x ^ 2 - divOp ((fderiv ℝ V x).comp (fderiv ℝ V x))

/-- The second-order volume variation is a divergence. -/
def volumeFlux (V : Space → Space) (x : Space) : Space :=
  fieldDiv V x • V x - fderiv ℝ V x (V x)

theorem trace_eq : fieldDiv V = divergenceCLM ∘ fderiv ℝ V := by
  funext y
  rw [fieldDiv,divOp_eq_divergence]
  rfl

theorem div_smooth (cv : ContDiff ℝ 2 V) : ContDiff ℝ 1 (fieldDiv V) := by
  rw [trace_eq]
  exact divergenceCLM.contDiff.comp (cv.fderiv_right (by norm_num))

theorem volume_smooth (cv : ContDiff ℝ 2 V) : ContDiff ℝ 1 (volumeFlux V) :=
  ((div_smooth cv).smul (cv.of_le (by norm_num))).sub
    ((cv.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply (cv.of_le (by norm_num)))

theorem volume_div (cv : ContDiff ℝ 2 V) (x : Space) :
    fieldDiv (volumeFlux V) x = jacSecond V x := by
  have a := cv.differentiable (by norm_num) x
  have b := (cv.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable one_ne_zero x
  have d := (div_smooth cv).differentiable one_ne_zero x
  have sym := (cv.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have dz : fderiv ℝ (fieldDiv V) x (V x) = divOp ((fderiv ℝ (fderiv ℝ V) x).flip (V x)) := by
    rw [trace_eq,fderiv_comp x divergenceCLM.differentiableAt b,
      divergenceCLM.fderiv,ContinuousLinearMap.comp_apply,divOp_eq_divergence]
    have e : fderiv ℝ (fderiv ℝ V) x (V x) = (fderiv ℝ (fderiv ℝ V) x).flip (V x) :=
      ContinuousLinearMap.ext fun y => sym (V x) y
    rw [e]
    rfl
  change fieldDiv ((fun y => fieldDiv V y • V y) - (fun y => fderiv ℝ V y (V y))) x = _
  have dm : DifferentiableAt ℝ (fun y => fieldDiv V y • V y) x := d.smul a
  rw [fieldDiv,fderiv_sub dm (b.clm_apply a),divOp_sub,← fieldDiv,
    fieldDiv_smul d a,QSRank.along,dz,fderiv_clm_apply b a,jacSecond]
  rw [show ∀ J K : Space →L[ℝ] Space, divOp (J+K) = divOp J + divOp K from
    fun J K => by simp [divOp,Finset.sum_add_distrib] ]
  ring

/-- Part of the transport correction with only one derivative on the
background field after taking curl. -/
def transpose (V B : Space → Space) (x : Space) : Space :=
  (fderiv ℝ V x).adjoint (B x)

theorem transpose_smooth (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (transpose V B) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (adj.contDiff.comp (cv.fderiv_right (by norm_num))).clm_apply cb

private theorem transpose_deriv (cv : ContDiff ℝ 2 V) (db : DifferentiableAt ℝ B x)
    (v w : Space) :
    ⟪fderiv ℝ (transpose V B) x v,w⟫ = ⟪fderiv ℝ B x v,fderiv ℝ V x w⟫ +
      ⟪B x,fderiv ℝ (fderiv ℝ V) x v w⟫ := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have b := (cv.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable one_ne_zero x
  have d := (adj.hasFDerivAt.comp x b.hasFDerivAt).clm_apply db.hasFDerivAt
  change ⟪fderiv ℝ (fun y => (adj ∘ fderiv ℝ V) y (B y)) x v,w⟫ = _
  rw [d.fderiv,add_apply,inner_add_left]
  exact congrArg₂ (· + ·)
    (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ V x) w (fderiv ℝ B x v))
    (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ (fderiv ℝ V) x v) w (B x))

theorem transpose_curl (cv : ContDiff ℝ 2 V) (db : DifferentiableAt ℝ B x) :
    ⟪fieldCurl (transpose V B) x,cross (V x) (B x)⟫ =
      ⟪fderiv ℝ B x (V x),fderiv ℝ V x (B x)⟫ -
      ⟪fderiv ℝ B x (B x),fderiv ℝ V x (V x)⟫ := by
  have cyclic (u v w : Space) : ⟪u,cross v w⟫ = ⟪cross w u,v⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [cyclic,fieldCurl,Kinetic.inner_cross_curlOp,transpose_deriv cv db,transpose_deriv cv db,
    cv.contDiffAt.isSymmSndFDerivAt (by simp) (V x) (B x)]
  ring

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
