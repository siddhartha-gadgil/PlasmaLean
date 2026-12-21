/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCenteredBound

/-! # Positivity of the response to a vertical translation -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {s Ω μ m : ℝ} {P z : ℝ → ℝ}

/-- For a multiplier at most one, evaluate at the predecessor of a
minimum. For a multiplier at least one, evaluate at a maximum. -/
theorem Centered.positive_response (hz : Centered s Ω μ m P z)
    (hs : s ≠ 0) (hm : 0 ≤ μ) (pos : ∀ t, 0 < P t) :
    ∀ t, 0 < m + (1-μ)/s^2 * z t := by
  have range (x : ℝ) : ∃ y ∈ Icc (0:ℝ) (2*π), z x = z y := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    rw [zero_add] at hn
    exact ⟨_,Ico_subset_Icc_self hn,(hz.2.1.sub_zsmul_eq n).symm⟩
  intro t
  have hp := sq_pos_of_ne_zero hs
  suffices step : ∃ x, z (x+Ω)-μ*z x ≤ (1-μ)*z t by
    obtain ⟨x,hx⟩ := step
    rw [hz.2.2] at hx
    rw [div_mul_eq_mul_div,← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ hp]
    linarith [mul_pos hp (pos x)]
  rcases le_total μ 1 with h|h
  · obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr two_pi_pos.le) hz.1.continuousOn
    have low (x : ℝ) : z a ≤ z x := by
      obtain ⟨y,hy,e⟩ := range x
      exact (ha hy).trans_eq e.symm
    refine ⟨a-Ω,?_⟩
    rw [sub_add_cancel]
    linarith [mul_le_mul_of_nonneg_left (low (a-Ω)) hm,
      mul_le_mul_of_nonneg_left (low t) (sub_nonneg.mpr h)]
  · obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr two_pi_pos.le) hz.1.continuousOn
    have high (x : ℝ) : z x ≤ z a := by
      obtain ⟨y,hy,e⟩ := range x
      exact e.trans_le (ha hy)
    exact ⟨a,by linarith [high (a+Ω),mul_le_mul_of_nonneg_left (high t) (sub_nonneg.mpr h)]⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
