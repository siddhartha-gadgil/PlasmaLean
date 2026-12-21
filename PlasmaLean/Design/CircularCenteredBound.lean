/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularReducedStep

/-! # Maximum principle for a constant nonnegative multiplier -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set

/-- The scaled solution is bounded by the centered forcing, including
at the unit multiplier where the scaling vanishes. -/
theorem Centered.scaled_bound {s Ω μ m M : ℝ} {f v : ℝ → ℝ}
    (h : Centered s Ω μ m f v) (hs : s ≠ 0) (hμ : 0 ≤ μ)
    (b : ∀ x, |f x-m| ≤ M) (x : ℝ) : |(1-μ)/s^2 * v x| ≤ M := by
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr two_pi_pos.le)
    h.1.abs.continuousOn
  have high (t : ℝ) : |v t| ≤ |v y| := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hn
    have he := hy (Ico_subset_Icc_self hn)
    change |v (t - n • (2*π))| ≤ |v y| at he
    rwa [(h.2.1.zsmul n).sub_eq t] at he
  have step (t : ℝ) : |v (t+Ω) - μ*v t| ≤ s^2*M := by
    rw [h.2.2 t,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (b t) (sq_nonneg _)
  rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg s),div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hs)).mpr
  refine (mul_le_mul_of_nonneg_left (high x) (abs_nonneg _)).trans ?_
  rcases le_total μ 1 with small|large
  · have he := (abs_sub_abs_le_abs_sub _ _).trans (step (y-Ω))
    rw [sub_add_cancel,abs_mul,abs_of_nonneg hμ] at he
    rw [abs_of_nonneg (sub_nonneg.mpr small)]
    linarith [mul_le_mul_of_nonneg_left (high (y-Ω)) hμ]
  · have he := abs_sub_abs_le_abs_sub (μ*v y) (v (y+Ω))
    rw [abs_sub_comm,abs_mul,abs_of_nonneg hμ] at he
    rw [abs_of_nonpos (sub_nonpos.mpr large)]
    linarith [high (y+Ω),step y]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
