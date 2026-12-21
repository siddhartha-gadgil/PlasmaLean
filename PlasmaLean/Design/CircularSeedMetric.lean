/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Pressure metric estimates along and across the seed field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {K B : ℝ × ℝ → Space} {G w : ℝ × ℝ → ℝ} {ι M t b C : ℝ}

private theorem radial_bound (r : ℝ) (ht : 0 ≤ t) :
    √(r^2+2*t)*r ≤ r^2+t := by
  nlinarith [sq_nonneg (√(r^2+2*t)-r),Real.sq_sqrt (show 0 ≤ r^2+2*t by positivity)]

theorem seed_slope (dual : ∀ q v, ⟪B q,fderiv ℝ K q v⟫ = fderiv ℝ G q v)
    (dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q)
    (wp : ∀ q, 0 ≤ w q) (wb : ∀ q, w q ≤ M) (ht : 0 ≤ t) :
    ∀ q, ‖pressureMetric K B t q (ι,1)‖ ≤ fderiv ℝ G q (ι,1) + t*M := by
  intro q
  rw [pressureMetric,smul_apply,← dual,dk,norm_smul,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (wp q),
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left (radial_bound ‖B q‖ ht) (wp q),
    mul_le_mul_of_nonneg_left (wb q) ht]

theorem seed_metric_error (dual : ∀ q v, ⟪B q,fderiv ℝ K q v⟫ = fderiv ℝ G q v)
    (nz : ∀ q, B q ≠ 0) (lo : ∀ q, b ≤ ‖B q‖) (bp : 0 < b)
    (hi : ∀ q v, ‖pressureMetric K B 0 q v‖ ≤ C * ‖v‖) (ht : 0 ≤ t) :
    ∀ q v, fderiv ℝ G q v ≤ ⟪‖B q‖⁻¹ • B q,pressureMetric K B t q v⟫ +
      (C/b^2)*t*‖v‖ := by
  intro q v
  have rp := norm_pos_iff.mpr (nz q)
  let a := ‖B q‖⁻¹ * √(‖B q‖^2+2*t) - 1
  have ap : 0 ≤ a := by
    rw [show a = √(‖B q‖^2+2*t)/‖B q‖ - 1 by rw [div_eq_inv_mul]]
    exact sub_nonneg.mpr ((one_le_div rp).mpr
      ((Real.le_sqrt rp.le (by positivity)).mpr (by linarith)))
  have ab : a ≤ t / b^2 := by
    refine le_trans (b := t / ‖B q‖^2) ?_ (div_le_div_of_nonneg_left ht (by positivity)
      (pow_le_pow_left₀ bp.le (lo q) 2))
    unfold a
    field_simp
    linarith [radial_bound ‖B q‖ ht]
  have hv := hi q v
  rw [pressureMetric,smul_apply,mul_zero,add_zero,Real.sqrt_sq rp.le,norm_smul,
    Real.norm_of_nonneg rp.le] at hv
  have neg : -⟪B q,fderiv ℝ K q v⟫ ≤ ‖B q‖*‖fderiv ℝ K q v‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have e := mul_le_mul ab hv (by positivity) (by positivity)
  rw [pressureMetric,smul_apply,real_inner_smul_left,real_inner_smul_right,← dual]
  have d := (mul_le_mul_of_nonneg_left neg ap).trans e
  unfold a at d
  rw [div_eq_mul_inv] at d ⊢
  linarith

end PlasmaLean.Circular.Construction.Flow
