/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.FilamentSmooth

/-! # The alternating loop derivative as a dipole field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields
open scoped RealInnerProductSpace

private theorem radial_identity (u v x : Space) (a b : ℝ) (h : 3 * a = b * ‖x‖^2) :
    let M := fun w : Space => a • w - (b * ⟪x,w⟫) • x
    cross u (M v) - cross v (M u) = - M (cross u v) := by
  have hin (w : Space) : ⟪x,w⟫ = x 0 * w 0 + x 1 * w 1 + x 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  dsimp only
  ext i
  fin_cases i <;>
    simp [hin,(cross_coords _ _).1,(cross_coords _ _).2.1,(cross_coords _ _).2.2]
  · linear_combination (u 1 * v 2 - u 2 * v 1) * h
  · linear_combination (u 2 * v 0 - u 0 * v 2) * h
  · linear_combination (u 0 * v 1 - u 1 * v 0) * h

theorem dipole_formula (u v : Space) {x : Space} (hx : x ≠ 0) :
    cross u (fderiv ℝ inverseCube x v) - cross v (fderiv ℝ inverseCube x u) =
    - fderiv ℝ inverseCube x (cross u v) := by
  have hn := norm_pos_iff.mpr hx
  have e (w : Space) : fderiv ℝ inverseCube x w =
      (‖x‖^3)⁻¹ • w - ((3/‖x‖^5) * ⟪x,w⟫) • x := by
    rw [fderiv_inverseCube_apply hx, div_mul_eq_mul_div]
  simp only [e]
  exact radial_identity u v x _ _ (by field_simp)

end PlasmaLean.Circular.CoilControl
