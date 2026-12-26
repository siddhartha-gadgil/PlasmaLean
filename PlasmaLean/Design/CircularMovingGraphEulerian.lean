/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMetricVariation

/-! # The Eulerian correction as a curl -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace GraphMetric

open MeasureTheory
open scoped RealInnerProductSpace

variable {B V : Space → Space} {x : Space}

/-- For a closed background field, the derivative of its scalar contraction
with the velocity consists of the advective and transpose terms. -/
theorem contraction_gradient (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (cb : fieldCurl B x = 0) :
    gradient (fun y => ⟪B y,V y⟫) x =
      fderiv ℝ B x (V x) + (fderiv ℝ V x).adjoint (B x) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,fderiv_inner_apply ℝ db dv w,inner_add_left,
    ContinuousLinearMap.adjoint_inner_left,inner_apply_symm_of_curlOp_eq_zero cb w (V x),
    add_comm]

/-- Removing the material gradient from the metric source leaves the
first-order transport contribution. -/
theorem eulerian_transport (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (cb : fieldCurl B x = 0) :
    firstVariation V x (B x) + gradient (fun y => ⟪B y,V y⟫) x =
      fieldDiv V x • B x - fderiv ℝ V x (B x) + fderiv ℝ B x (V x) := by
  rw [contraction_gradient db dv cb]
  simp only [firstVariation,sub_apply,smul_apply,ContinuousLinearMap.id_apply]
  abel

/-- The solenoidal background makes the transport term exactly the curl of
the background crossed with the velocity. -/
theorem transport_curl (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (zb : fieldDiv B x = 0) :
    fieldDiv V x • B x - fderiv ℝ V x (B x) + fderiv ℝ B x (V x) =
      fieldCurl (fun y => cross (B y) (V y)) x := by
  have d := crossBilinear.hasFDerivAt_of_bilinear db.hasFDerivAt dv.hasFDerivAt
  have decomp (L : Space →L[ℝ] Space) (u : Space) : L u = u 0 • L (Vacuum.coordVec 0) +
      u 1 • L (Vacuum.coordVec 1) + u 2 • L (Vacuum.coordVec 2) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    congr 1
    ext j
    fin_cases j <;> simp [Vacuum.coordVec]
  have full : fieldCurl (fun y => cross (B y) (V y)) x =
      fieldDiv V x • B x - fieldDiv B x • V x - fderiv ℝ V x (B x) + fderiv ℝ B x (V x) := by
    rw [decomp (fderiv ℝ V x) (B x),decomp (fderiv ℝ B x) (V x),fieldCurl]
    erw [d.fderiv]
    ext j
    fin_cases j <;> simp [curlOp,fieldDiv,divOp,Fin.sum_univ_three,crossBilinear_apply,
      cross,crossProduct] <;> ring
  rw [full,zb,zero_smul,sub_zero]

/-- Eulerian form of the linearized metric and material gradient pairing. -/
theorem eulerian_curl (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (cb : fieldCurl B x = 0) (zb : fieldDiv B x = 0) :
    firstVariation V x (B x) + gradient (fun y => ⟪B y,V y⟫) x =
      fieldCurl (fun y => cross (B y) (V y)) x :=
  (eulerian_transport db dv cb).trans (transport_curl db dv zb)

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
