/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Quadratic decay in the pressure iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory


/-- Geometric losses are absorbed by quadratic convergence. The weighted total
also bounds cumulative corrections linear in the weighted defect. -/
theorem newton_decay {A B : ℝ} {e : ℕ → ℝ} (ha : 0 < A) (hb : 1 ≤ B)
    (hn : ∀ n, 0 ≤ e n) (step : ∀ n : ℕ, e (n+1) ≤ A * B^n * (e n)^2)
    (small : A*B*e 0 ≤ 1/2) :
    (∀ n : ℕ, A * B^(n+1) * e n ≤ (1/2:ℝ)^(2^n)) ∧
    Summable (fun n : ℕ => B^n * e n) ∧ (∑' n : ℕ, B^n * e n) ≤ 2 * e 0 := by
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have decay (n : ℕ) : A * B^(n+1) * e n ≤ (1/2:ℝ)^(2^n) := by
    induction n with
    | zero => simpa using small
    | succ n ih =>
      calc
        _ ≤ A * B^(n+1+1) * (A * B^n * (e n)^2) :=
          mul_le_mul_of_nonneg_left (step n) (by positivity)
        _ = (A * B^(n+1) * e n)^2 := by simp only [pow_succ]; ring
        _ ≤ ((1/2:ℝ)^(2^n))^2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (hn n)) ih _
        _ = _ := by rw [← pow_mul, pow_succ (2 : ℕ) n]
  have geo (n : ℕ) : B^n * e n ≤ e 0 * (1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have half : A * B^(n+1) * e n ≤ 1/2 :=
        (decay n).trans (pow_le_of_le_one (by norm_num) (by norm_num) (by positivity))
      calc
        _ ≤ B^(n+1) * (A * B^n * (e n)^2) := mul_le_mul_of_nonneg_left (step n) (by positivity)
        _ = (A * B^(n+1) * e n) * (B^n * e n) := by ring
        _ ≤ 1/2 * (e 0 * (1/2)^n) :=
          mul_le_mul half ih (mul_nonneg (by positivity) (hn n)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have major := (summable_geometric_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).mul_left (e 0)
  have s := Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg bp.le n) (hn n)) geo major
  refine ⟨decay, s, (s.tsum_le_tsum geo major).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end PlasmaLean.Circular.CoilControl
