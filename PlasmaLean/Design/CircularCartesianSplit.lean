/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianMap

/-! # The volume-preserving split into disk coordinates and angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open MeasureTheory WithLp Fields

private def splitIso : Space ≃ₗᵢ[ℝ] WithLp 2 (DiskPoint × ℝ) where
  toFun x := toLp 2 (split3 x)
  invFun q := toLp 2 ![q.fst 0,q.snd,q.fst 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv q := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  map_add' x y := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  map_smul' a x := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  norm_map' x := by
    change ‖toLp 2 (split3 x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖(split3 x).1‖ ^ 2 + ‖(split3 x).2‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three]
    simp [split3,Real.norm_eq_abs]
    ring

theorem split3_bijective : Function.Bijective split3 :=
  (ofLp_bijective 2).comp splitIso.bijective

theorem split3_preserving : MeasurePreserving split3 volume volume :=
  (WithLp.volume_preserving_ofLp DiskPoint ℝ).comp splitIso.measurePreserving

end PlasmaLean.Circular.CoilControl
