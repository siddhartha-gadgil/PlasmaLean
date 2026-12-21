/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermFrequency

/-! # Signed small divisors for the normalized angular shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real CircleEquation

theorem good_divisors {τ s r : ℝ} (ht : τ ≠ 0) (hs : s ≠ 0) (hf : GoodFrequency τ s r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℤ, k ≠ 0 → ∀ m : ℤ,
      γ ≤ |(k:ℝ)|^2 * |(k:ℝ)*(shift τ s r/(2*π)) - m| := by
  obtain ⟨γ,hγ,_,h⟩ := hf.retained_shift ht hs
  refine ⟨2*γ,by positivity,?_⟩
  intro k hk m
  let a := shift τ s r / (2*π)
  have pk : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have cast : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have pos : 1 ≤ |(k:ℝ)| := by rw [← cast]; exact_mod_cast pk
  have raw : 2*γ / |(k:ℝ)| ≤ |(k:ℝ)*a - m| := by
    rcases lt_or_gt_of_ne hk with neg|positive
    · have u := h k.natAbs pk (-m)
      rw [cast,pow_one,Int.cast_neg] at u
      have n : (k:ℝ) < 0 := by exact_mod_cast neg
      rw [abs_of_neg n] at u
      rw [abs_of_neg n,← abs_neg ((k:ℝ)*a - m),neg_sub,sub_eq_add_neg,← neg_mul,add_comm]
      simpa only [sub_neg_eq_add] using u
    · have u := h k.natAbs pk m
      rw [cast,pow_one] at u
      simpa only [abs_of_pos (show (0:ℝ) < k by exact_mod_cast positive)] using u
  rw [div_le_iff₀ (zero_lt_one.trans_le pos), mul_comm _ |(k:ℝ)|] at raw
  exact raw.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ pos (by norm_num : (2:ℕ) ≠ 0)) (abs_nonneg _))

end PlasmaLean.Circular.Construction.Flow
