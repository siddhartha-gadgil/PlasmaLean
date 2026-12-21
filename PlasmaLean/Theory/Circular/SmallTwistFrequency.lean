/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # A Diophantine frequency in every short real interval -/

public section
namespace PlasmaLean.Circular
open Real Set

/-- The conjugate product is a nonzero integer, and if the error is
small then the conjugate factor is bounded by four times the denominator. -/
theorem sqrt_two_gap (q : ℕ) (hq : 0 < q) (j : ℤ) :
    1/4 ≤ (q:ℝ) * |q*√2-j| := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  by_cases he : 1 ≤ |(q:ℝ)*√2-j|
  · nlinarith
  have irr : Irrational ((q:ℝ)*√2) := by
    rw [mul_comm]
    exact irrational_sqrt_two.mul_natCast hq.ne'
  let n : ℤ := 2*(q:ℤ)^2-j^2
  have eq : (n:ℝ) = (q*√2-j)*(q*√2+j) := by
    rw [mul_comm,← sq_sub_sq,mul_pow,sq_sqrt (by norm_num)]
    unfold n
    push_cast
    ring
  have hn : n ≠ 0 := by
    intro h
    have h₁ := irr.ne_int j
    have h₂ := irr.ne_int (-j)
    rw [Int.cast_neg] at h₂
    rw [h,Int.cast_zero] at eq
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (mt eq_neg_of_add_eq_zero_left h₂) eq.symm
  have gap : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [eq,abs_mul] at gap
  have upper : |(q:ℝ)*√2+j| ≤ 4*q := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (not_le.mp he)
    have u := mul_le_mul_of_nonneg_left sqrt_two_lt_three_halves.le (by positivity : (0:ℝ) ≤ q)
    have v : 0 ≤ (q:ℝ)*√2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left upper (abs_nonneg ((q:ℝ)*√2-j))]

/-- A translate of a rescaled irrational fits in the interval, with a
Diophantine constant proportional to the interval length. -/
theorem select_frequency {a b : ℝ} (h : a < b) (short : b-a ≤ 1) :
    ∃ x ∈ Set.Icc a b, ∀ q : ℕ, 0 < q → ∀ k : ℤ, (b-a)/16 ≤ (q:ℝ)*|q*x-k| := by
  have hd : 0 < b-a := sub_pos.mpr h
  let N := ⌈1/(b-a)⌉
  have hn : 1/(b-a) ≤ (N:ℝ) := Int.le_ceil _
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn
  have lo := (div_le_iff₀ hd).mp hn
  have hi : (N:ℝ)*(b-a) ≤ 2 := by
    have ht : (N:ℝ) < 1/(b-a)+1 := Int.ceil_lt_add_one _
    have hu := (lt_div_iff₀ hd).mp (show (N:ℝ)-1 < 1/(b-a) by linarith)
    linarith
  let m := ⌈(N:ℝ)*a-√2⌉
  have hm : (N:ℝ)*a-√2 ≤ m := Int.le_ceil _
  have hm' : (m:ℝ) < (N:ℝ)*a-√2+1 := Int.ceil_lt_add_one _
  refine ⟨((m:ℝ)+√2)/N,⟨(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  intro q hq k
  have gap := sqrt_two_gap q hq (N*k-q*m)
  push_cast at gap
  have eq : (q:ℝ)*(((m:ℝ)+√2)/N)-k = (q*√2-(N*k-q*m:ℝ))/N := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos hp,← mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  linarith

end PlasmaLean.Circular
