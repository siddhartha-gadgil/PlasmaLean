/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianMap

/-! # Derivative determinant of the conductor chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Mount
open Fields Real Vacuum
open scoped ContDiff

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem chart_smooth (m : Mount) : ContDiff ℝ ∞ m.chart := by
  change ContDiff ℝ ∞ (fun x : Space =>
    m.y + x 2 • cross m.u m.v + (m.R + x 0) • (cos (x 1) • m.u + sin (x 1) • m.v))
  fun_prop

theorem cartesian_det (m : Mount) (x : Space) : (fderiv ℝ m.chart x).det = m.R + x 0 := by
  have d (i : Fin 3) : HasDerivAt (fun s : ℝ => m.chart (x + s • coordVec i))
      (fderiv ℝ m.chart x (coordVec i)) 0 := by
    have h : HasDerivAt (fun s : ℝ => x + s • coordVec i) (coordVec i) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (coordVec i)).const_add x)
    refine HasFDerivAt.comp_hasDerivAt (l := m.chart) (l' := fderiv ℝ m.chart x) 0 ?_ h
    simpa using (m.chart_smooth.differentiable (by simp) x).hasFDerivAt
  let p := (split3 x).1
  have a := d 0
  have b := d 1
  have c := d 2
  have h₀ : (fun s : ℝ => m.chart (x + s • coordVec 0)) =
      fun s : ℝ => m.path (p + s • EuclideanSpace.single 0 (1 : ℝ)) (x 1) := by
    funext s
    simp [chart,split3,p,coordVec,path,bundlePath]
  have h₁ : (fun s : ℝ => m.chart (x + s • coordVec 1)) =
      fun s : ℝ => m.path p (x 1 + s) := by
    funext s
    simp [chart,split3,p,coordVec,path,bundlePath]
  have h₂ : (fun s : ℝ => m.chart (x + s • coordVec 2)) =
      fun s : ℝ => m.path (p + s • EuclideanSpace.single 1 (1 : ℝ)) (x 1) := by
    funext s
    simp [chart,split3,p,coordVec,path,bundlePath]
  rw [h₀] at a
  rw [h₁] at b
  rw [h₂] at c
  have db : DifferentiableAt ℝ (m.path p) (x 1) :=
    (ring_smooth _ _ _ _).differentiable (by simp) _
  have mid : HasDerivAt (fun s : ℝ => m.path p (x 1 + s)) (deriv (m.path p) (x 1)) 0 := by
    have k : HasDerivAt (m.path p) (deriv (m.path p) (x 1)) (x 1 + 0) := by
      simpa using db.hasDerivAt
    exact k.comp_const_add (x 1) 0
  rw [det_triple,a.unique (m.radial_partial p _),b.unique mid,c.unique (m.axial_partial p _)]
  exact m.jacobian p (x 1)

end PlasmaLean.Circular.CoilControl.Mount
