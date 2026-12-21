/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGraphGerm

/-! # The Jacobian determinant of the positive-action polar chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set Control

theorem plane_det_formula (D : Plane →L[ℝ] Plane) :
    D.det = (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem polar_det (A B : ℝ) {x : Plane} (hx : 0 < x.2) :
    (fderiv ℝ (polarPoint A B) x).det = A*B/2 := by
  have dr := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sqrt hx.ne'
  have da := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have h := (dr.fun_mul (da.cos.const_mul A)).prodMk (dr.fun_mul (da.sin.const_mul (-B)))
  change (fderiv ℝ (fun v : Plane =>
    (√v.2 * (A * cos v.1),√v.2 * (-B * sin v.1))) x).det = _
  rw [h.fderiv, plane_det_formula]
  simp [ContinuousLinearMap.prod_apply]
  have pr := sqrt_pos.mpr hx
  field_simp
  linear_combination A * B * (sin_sq_add_cos_sq x.1)

theorem polar_det_ne {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {x : Plane} (hx : 0 < x.2) :
    (fderiv ℝ (polarPoint A B) x).det ≠ 0 := by
  rw [polar_det A B hx]
  positivity

end PlasmaLean.Circular.Construction.Flow
