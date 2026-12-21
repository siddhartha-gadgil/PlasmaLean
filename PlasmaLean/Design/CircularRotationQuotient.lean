/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationDivisor

/-! # Fourier quotient decay and the rotation equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open CircleEquation Real

theorem quotient_decay {τ s r A b : ℝ} {a : ℤ → ℂ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0)
    (hs : s ≠ 0) (ha : 0 ≤ A) (h : ∀ k : ℤ, ‖a k‖ ≤ A * Real.exp (-(b*|(k:ℝ)|))) (k : ℤ) :
    ‖a k / divisor (shift τ s r) k‖ ≤
    (A / (s^2 * (|τ|/(4*π)))) * |(k:ℝ)|^1 * Real.exp (-(b*|(k:ℝ)|)) := by
  by_cases hk : k = 0
  · simp [hk,divisor]
  have lb := lower hf k hk
  have pos := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lb) (abs_nonneg _)
  rw [norm_div,pow_one,div_le_iff₀ pos]
  refine (h k).trans ?_
  calc
    _ = A / (s^2 * (|τ|/(4*π))) * Real.exp (-(b*|(k:ℝ)|)) * (s^2 * (|τ|/(4*π))) := by
      field_simp
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left lb
        (show 0 ≤ A / (s^2 * (|τ|/(4*π))) * Real.exp (-(b*|(k:ℝ)|)) by positivity) using 1
      ring

theorem quotient_eq {τ s r : ℝ} {a : ℤ → ℂ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0)
    (hs : s ≠ 0) (az : a 0 = 0) (k : ℤ) (z : ℂ) :
    (a k / divisor (shift τ s r) k) * Complex.exp (Complex.I*k*(z+shift τ s r)) -
    (a k / divisor (shift τ s r) k) * Complex.exp (Complex.I*k*z) =
    a k * Complex.exp (Complex.I*k*z) := by
  by_cases hk : k = 0
  · simp [hk,az]
  have lb := lower hf k hk
  have pos := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lb) (abs_nonneg _)
  rw [mul_add,Complex.exp_add,← mul_sub,← mul_sub_one,← divisor,
    mul_left_comm,div_mul_cancel₀ _ (norm_pos_iff.mp pos),mul_comm]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
