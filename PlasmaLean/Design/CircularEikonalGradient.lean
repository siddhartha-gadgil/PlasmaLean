/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw

/-! # Saturation of the eikonal bound determines the surface gradient norm -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Fields
open scoped RealInnerProductSpace

theorem eikonal_gradient {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {r : ℝ}
    (hi : Function.Injective (fderiv ℝ K q)) (hr : 0 ≤ r)
    (le : ∀ v, fderiv ℝ F q v ≤ r * ‖fderiv ℝ K q v‖)
    (sat : ∃ v, v ≠ 0 ∧ r * ‖fderiv ℝ K q v‖ ≤ fderiv ℝ F q v) :
    ‖surfaceGrad K F q‖ = r := by
  obtain ⟨⟨u,hu⟩,dual⟩ := surfaceGrad_spec (F := F) hi
  apply le_antisymm
  · have b := le u
    rw [← dual u,hu,real_inner_self_eq_norm_sq,sq] at b
    rcases (norm_nonneg (surfaceGrad K F q)).eq_or_lt with h | h
    · exact h.symm.trans_le hr
    exact le_of_mul_le_mul_right b h
  · obtain ⟨v,hv,h⟩ := sat
    have pos : 0 < ‖fderiv ℝ K q v‖ := norm_pos_iff.mpr
      (fun eq => hv (hi (eq.trans (map_zero _).symm)))
    rw [← dual v] at h
    exact le_of_mul_le_mul_right (h.trans (real_inner_le_norm _ _)) pos

end PlasmaLean.Circular.Construction.Flow
