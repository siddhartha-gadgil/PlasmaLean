/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

/-! # Lower bound for the small divisors of a rotation -/

@[expose] public section
namespace PlasmaLean.Circular
open Real

/-- A Diophantine lower bound for rational approximation gives a chord
bound for the Fourier multipliers of the rotation cohomology equation. -/
theorem frequency_divisor {x d : ℝ} (_hd : 0 < d)
    (h : ∀ q : ℕ, 0 < q → ∀ k : ℤ, d ≤ (q:ℝ)*|q*x-k|) (q : ℕ) (hq : 0 < q) :
    4*d ≤ (q:ℝ) * ‖Complex.exp (((2*Real.pi*(q*x) : ℝ) : ℂ)*Complex.I) - 1‖ := by
  let k := round (q*x)
  have hk : |π*(q*x-k)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round (q*x)) pi_pos.le).trans_eq (by ring)
  have hs := mul_abs_le_abs_sin hk
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne',
    show π*(q*x-k) = π*(q*x) - k*π by ring,
    sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at hs
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2*π*(q*x)/2 = π*(q*x) by ring]
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
  linarith [h q hq k]

end PlasmaLean.Circular
