/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Small divisors and loss of analytic width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

/-- The Diophantine inequality, including pure time modes. -/
theorem mode_divisor {ω γ : ℝ} (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (k : ℤ × ℤ) (hk : k ≠ 0) :
    γ ≤ |ω * (k.1:ℝ) + k.2| * (|(k.1:ℝ)| + |(k.2:ℝ)|)^3 := by
  obtain ⟨a,b⟩ := k
  dsimp only
  by_cases hz : a = 0
  · subst a
    have bn : b ≠ 0 := fun h => hk (by rw [h]; rfl)
    have bo : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |b| from Int.add_one_le_of_lt (abs_pos.mpr bn))
    simp only [Int.cast_zero, mul_zero, zero_add, abs_zero]
    exact (hg.trans bo).trans (le_mul_of_one_le_right (hp.le.trans (hg.trans bo)) (one_le_pow₀ bo))
  have p : 0 < a.natAbs := Int.natAbs_pos.mpr hz
  have cast : (a.natAbs:ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have lower : γ / |(a:ℝ)|^3 ≤ |ω * (a:ℝ) + b| := by
    rcases lt_or_gt_of_ne hz with h | h
    · have u := hw a.natAbs p b
      rw [cast, abs_of_neg (show (a:ℝ) < 0 by exact_mod_cast h)] at u
      rw [abs_of_neg (show (a:ℝ) < 0 by exact_mod_cast h), ← abs_neg (ω * (a:ℝ) + b),
        show -(ω * (a:ℝ) + b) = -(a:ℝ) * ω - b by ring]
      exact u
    · have u := hw a.natAbs p (-b)
      rw [cast, Int.cast_neg, sub_neg_eq_add, mul_comm _ ω] at u
      simpa only [abs_of_pos (show (0:ℝ) < a by exact_mod_cast h)] using u
  refine ((div_le_iff₀ (pow_pos (abs_pos.mpr (show (a:ℝ) ≠ 0 by exact_mod_cast hz)) 3)).mp
    lower).trans ?_
  gcongr
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- Absorb a polynomial Fourier multiplier by shrinking the strip. -/
theorem exp_power {x σ : ℝ} (hx : 0 ≤ x) (hs : 0 < σ) (n : ℕ) :
    x^n * Real.exp (-(σ*x)) ≤ (n.factorial:ℝ) / σ^n := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hs.le hx) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end PlasmaLean.Circular.CoilControl.Newton
