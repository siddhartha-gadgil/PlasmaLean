/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermSelection
public import PlasmaLean.Design.CircularIrrationalShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


/-! # Quantitative nonresonance of the normalized section shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real CircleEquation

private theorem chord_turn (x : ℝ) (k : ℤ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ |x - k*(2*π)| := by
  have h := norm_exp_I_mul_ofReal_sub_one_le (x := x - k*(2*π))
  rw [mul_comm,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_mul,Complex.ofReal_ofNat,sub_mul,mul_assoc (k:ℂ),Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I,div_one,Real.norm_eq_abs] at h
  exact h

theorem GoodFrequency.retained_shift {τ s r : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0)
    (hs : s ≠ 0) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      shift τ s r / (2*π) ∈ PlasmaLean.Circular.CoilControl.retained (2*γ) 1 := by
  let c := s^2 * (|τ|/(4*π))
  have pc : 0 < c := mul_pos (sq_pos_of_ne_zero hs) (div_pos (abs_pos.mpr ht) (by positivity))
  let γ := min 1 (c / (4*π))
  refine ⟨γ,by unfold γ; positivity,min_le_left _ _,?_⟩
  intro j hj k
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have up : c ≤ (j:ℝ)*|(j:ℝ)*shift τ s r - k*(2*π)| :=
    (hf.2 j hj).trans (mul_le_mul_of_nonneg_left (chord_turn _ k) pj.le)
  have lower := (le_div_iff₀ (by positivity : 0 < 4*π)).mp (show γ ≤ c/(4*π) from min_le_right _ _)
  rw [pow_one,← mul_div_assoc,div_sub' two_pi_pos.ne',mul_comm (2*π) (k:ℝ),abs_div,abs_of_pos two_pi_pos,
    div_le_div_iff₀ pj two_pi_pos]
  linarith

end PlasmaLean.Circular.Construction.Flow
