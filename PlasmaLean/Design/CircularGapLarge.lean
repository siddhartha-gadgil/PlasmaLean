/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # A resonance near a retained centre must have large denominator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {a γ h : ℝ} {m n j : ℕ}

theorem retained_irrational (hp : 0 < γ) (ha : a ∈ retained γ m) : Irrational a := by
  rintro ⟨q,rfl⟩
  have d := ha q.den q.den_pos q.num
  rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero),sub_self,abs_zero] at d
  exact (not_lt_of_ge d) (by have := q.den_pos; positivity)

theorem retained_mono (hp : 0 < γ) (ha : a ∈ retained γ m) (mn : m ≤ n) :
    a ∈ retained (γ/2) n := by
  intro j hj k
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  apply le_trans _ (ha j hj k)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ h1 mn)).trans
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem gap_large (hp : 0 < γ) (ha : a ∈ retained γ m)
    (mn : m ≤ n) (hj : 0 < j) (bad : (gap a h (γ/2) n j).Nonempty) :
    γ/2 / (j:ℝ)^m < j*h := by
  obtain ⟨x,hx,k,hk⟩ := bad
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have upper := (ha j hj k).trans (show |(j:ℝ)*a-k| ≤ |(j:ℝ)*x-k| + j*h by
    rw [show (j:ℝ)*a-k = (j*x-k) - j*(x-a) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (j:ℝ) by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)))
  have c := hk.trans_le (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ h1 mn))
  rw [div_right_comm] at c ⊢
  linarith

theorem gap_small (hp : 0 < γ) (ha : a ∈ retained γ m)
    (mn : m+3 ≤ n) (hj : 0 < j) (bad : (gap a h (γ/2) n j).Nonempty) :
    16 * (γ/2) / (j:ℝ)^n ≤ 16*h * (1/(j:ℝ)^2) := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have e := gap_large hp ha (by omega : m ≤ n) hj bad
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ h1 mn)).trans
  rw [pow_add]
  field_simp at e ⊢
  linarith

end PlasmaLean.Circular.CoilControl
