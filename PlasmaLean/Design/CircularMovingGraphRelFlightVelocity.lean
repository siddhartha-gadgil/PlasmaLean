/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFlight


/-! # Relativistic velocity derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open Fields Collision Average
open scoped RealInnerProductSpace
variable {m : ℝ}
theorem energy_mass (m : ℝ) (p : Space) : m ≤ H m p :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem energy_norm (m : ℝ) (p : Space) : ‖p‖ ≤ H m p :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem energy_diff (m : ℝ) (x y : Space) : |H m x - H m y| ≤ ‖x-y‖ := by
  have b (p : Space) : H m p ^2 = m^2+‖p‖^2 := Real.sq_sqrt (by positivity)
  have u (p q : Space) : H m p ≤ H m q + ‖p-q‖ := by
    apply le_of_sq_le_sq _ (add_nonneg ((norm_nonneg _).trans (energy_norm m q)) (norm_nonneg _))
    nlinarith [b p,b q,pow_le_pow_left₀ (norm_nonneg p) (norm_le_norm_sub_add p q) 2,
      mul_le_mul_of_nonneg_right (energy_norm m q) (norm_nonneg (p-q))]
  have a := u y x
  rw [norm_sub_rev] at a
  exact abs_le.mpr ⟨by linarith,by linarith [u x y]⟩

theorem velocity_diff (hm : 0 < m) (x y : Space) : ‖V m x - V m y‖ ≤ 2/m*‖x-y‖ := by
  have h (p : Space) : H m p • V m p = p :=
    smul_inv_smul₀ (hm.trans_le (energy_mass m p)).ne' _
  have a : H m x • (V m x - V m y) = x-y + (H m y - H m x) • V m y := by
    rw [smul_sub,sub_smul,h,h]
    abel
  have t := norm_add_le (x-y) ((H m y - H m x) • V m y)
  rw [← a,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (hm.trans_le
    (energy_mass m x)),Real.norm_eq_abs,abs_sub_comm] at t
  have u := mul_le_of_le_one_right (abs_nonneg (H m x-H m y)) (V_bound hm y)
  field_simp
  nlinarith [energy_diff m x y,mul_le_mul_of_nonneg_right (energy_mass m x)
    (norm_nonneg (V m x - V m y))]

theorem radial_zero (hm : 0 < m) (p B : Space) :
    fderiv ℝ (fun y => (H m y)⁻¹) p (cross p B) = 0 := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq).const_add (m^2)).sqrt (by positivity)
  have r := (hasDerivAt_inv (hm.trans_le (energy_mass m p)).ne').comp_hasFDerivAt p d
  unfold H
  erw [r.fderiv]
  simp [inner_cross_left_self]

theorem velocity_deriv (hm : 0 < m) (p v : Space) :
    fderiv ℝ (V m) p v = (H m p)⁻¹ • v + fderiv ℝ (fun y => (H m y)⁻¹) p v • p := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq).const_add (m^2)).sqrt (by positivity)
  have r := (hasDerivAt_inv (hm.trans_le (energy_mass m p)).ne').comp_hasFDerivAt p d
  have g : DifferentiableAt ℝ (fun y => (H m y)⁻¹) p := r.differentiableAt
  unfold V
  erw [(g.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) p)).fderiv]
  simp
