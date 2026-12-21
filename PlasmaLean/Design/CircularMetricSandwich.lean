/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw

/-! # Bracketing the target pressure by rescaling an approximate trace -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Fields

theorem metric_sandwich {B U : Space} {A e t : ℝ} (pa : 0 < A)
    (lower : 1 ≤ A*‖B‖^2) (ht : 0 ≤ t) (he : 0 ≤ e) (small : A*e ≤ 1/2)
    (err : |‖U‖^2-‖B‖^2-2*t| ≤ e) :
    ‖(1-A*e) • U‖^2 ≤ ‖B‖^2+2*t ∧ ‖B‖^2+2*t ≤ ‖(1+A*e) • U‖^2 := by
  have p : 0 ≤ A*e := mul_nonneg pa.le he
  obtain ⟨lo,hi⟩ := abs_le.mp err
  have h : 1 ≤ A*(‖B‖^2 + 2*t) := by nlinarith
  have half : 1/2 ≤ A*‖U‖^2 := by
    linarith [mul_le_mul_of_nonneg_left lo pa.le]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  constructor
  · calc
      _ ≤ (1-A*e)*‖U‖^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ (1-A*e)*(‖B‖^2+2*t+e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h he,
        mul_nonneg p he]
  · calc
      _ ≤ (1+2*(A*e))*‖U‖^2 := by linarith [mul_le_mul_of_nonneg_right half he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A*e)]) (sq_nonneg _)

end PlasmaLean.Circular.Construction.Flow
