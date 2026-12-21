/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Comparing directions in a nearly sharp triangle inequality -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Real

open Fields
open scoped RealInnerProductSpace

theorem cone_comparison {A : ℝ × ℝ →L[ℝ] Space} {U V : ℝ × ℝ} {C c r : ℝ}
    (rp : 0 < r) (cp : 0 < c) (Cp : 0 < C)
    (cr : c*r ≤ ‖A U‖) (cv : c*r ≤ ‖A V‖) (big : ‖A U‖ ≤ C*r) (bigv : ‖A V‖ ≤ C*r)
    (gap : ‖A U‖ + ‖A V‖ - ‖A (U+V)‖ ≤ C*r^2) :
    ‖‖A U‖⁻¹ • A U - ‖A V‖⁻¹ • A V‖ ≤ (2*C/c)*Real.sqrt r := by
  have up := (mul_pos cp rp).trans_le cr
  have vp := (mul_pos cp rp).trans_le cv
  let d := ‖‖A U‖⁻¹ • A U - ‖A V‖⁻¹ • A V‖
  have pol : ‖A U‖ * ‖A V‖ * d^2 = (‖A U‖+‖A V‖)^2 - ‖A (U+V)‖^2 := by
    unfold d
    rw [norm_sub_sq_real, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr up),abs_of_pos (inv_pos.mpr vp),
      real_inner_smul_left,real_inner_smul_right,map_add,norm_add_sq_real]
    field_simp
    ring
  have sum : ‖A U‖ + ‖A V‖ + ‖A (U+V)‖ ≤ 4*C*r := by
    rw [map_add]
    linarith [norm_add_le (A U) (A V)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos cp rp))
  calc
    (c*r)^2*d^2 ≤ ‖A U‖ * ‖A V‖ * d^2 := by
      rw [sq (c*r)]
      gcongr
    _ = (‖A U‖+‖A V‖-‖A (U+V)‖) * (‖A U‖+‖A V‖+‖A (U+V)‖) := by rw [pol]; ring
    _ ≤ C*r^2*(4*C*r) := mul_le_mul gap sum (by positivity) (by positivity)
    _ = (c*r)^2*((2*C/c)*Real.sqrt r)^2 := by
      rw [mul_pow (2*C/c),Real.sq_sqrt rp.le]
      field_simp
      ring

theorem cone_sum_comparison {A : ℝ × ℝ →L[ℝ] Space} {U V : ℝ × ℝ} {C c r : ℝ}
    (rp : 0 < r) (cp : 0 < c) (Cp : 0 < C)
    (cr : c*r ≤ ‖A U‖) (cv : c*r ≤ ‖A V‖) (big : ‖A U‖ ≤ C*r) (bigv : ‖A V‖ ≤ C*r)
    (gap : ‖A U‖ + ‖A V‖ - ‖A (U+V)‖ ≤ C*r^2) :
    ‖‖A U‖⁻¹ • A U - ‖A (U+V)‖⁻¹ • A (U+V)‖ ≤ (4*C/c)*Real.sqrt r := by
  let a := ‖A U‖
  let b := ‖A V‖
  let u := a⁻¹ • A U
  let v := b⁻¹ • A V
  let w := ‖A (U+V)‖⁻¹ • A (U+V)
  have ap : 0 < a := (mul_pos cp rp).trans_le cr
  have bp : 0 < b := (mul_pos cp rp).trans_le cv
  have sp := add_pos ap bp
  have eu : a • u = A U := smul_inv_smul₀ ap.ne' _
  have ev : b • v = A V := smul_inv_smul₀ bp.ne' _
  have nu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap)]
    exact inv_mul_cancel₀ ap.ne'
  have d : ‖(a+b) • u - A (U+V)‖ = b * ‖u-v‖ := by
    rw [add_smul,eu,map_add,add_sub_add_left_eq_sub]
    conv => lhs; rw [← ev,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos bp]
  have d' : ‖A (U+V) - (a+b) • w‖ ≤ b * ‖u-v‖ := by
    by_cases zero : A (U+V) = 0
    · simp [zero,w,b]; positivity
    have pos := norm_pos_iff.mpr zero
    have nw : ‖w‖ = 1 := by
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    have e : A (U+V) - (a+b) • w = (‖A (U+V)‖-(a+b)) • w := by
      rw [sub_smul,show ‖A (U+V)‖ • w = A (U+V) from smul_inv_smul₀ pos.ne' _]
    rw [e,norm_smul,nw,mul_one,Real.norm_eq_abs,← d,norm_sub_rev]
    have h := abs_norm_sub_norm_le (A (U+V)) ((a+b) • u)
    rwa [norm_smul,nu,mul_one,Real.norm_eq_abs,abs_of_pos sp] at h
  have h : ‖u-v‖ ≤ (2*C/c)*Real.sqrt r := cone_comparison rp cp Cp cr cv big bigv gap
  apply le_of_mul_le_mul_left _ sp
  change (a+b) * ‖u-w‖ ≤ _
  calc
    _ = ‖(a+b) • u - (a+b) • w‖ := by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos sp]
    _ ≤ b * ‖u-v‖ + b * ‖u-v‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (A (U+V)) _).trans (add_le_add d.le d')
    _ ≤ (a+b) * ((2*C/c)*Real.sqrt r) + (a+b) * ((2*C/c)*Real.sqrt r) := by
      have le : b ≤ a+b := le_add_of_nonneg_left ap.le
      gcongr
    _ = _ := by ring

end PlasmaLean.Circular.Construction.Flow
