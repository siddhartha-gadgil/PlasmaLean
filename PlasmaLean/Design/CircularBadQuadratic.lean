/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs
public import Mathlib.NumberTheory.Real.Irrational

/-! # A uniform Diophantine estimate for quadratic perturbations of rationals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

open Real

theorem quadratic_spacing (m : ℤ) {s : ℝ} (hs : |s| = 1) {n : ℕ} (hn : 0 < n) :
    1/(5*(n:ℝ)) ≤ |(m:ℝ)+n*s*√2| := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have rt : √2 ≤ 2 := by nlinarith
  have nz : m^2 - 2*(n:ℤ)^2 ≠ 0 := by
    intro h
    have e : (m:ℝ)^2 = 2*(n:ℝ)^2 := by exact_mod_cast sub_eq_zero.mp h
    apply irrational_sqrt_two.ne_rational |m| n
    push_cast
    rw [eq_div_iff pn.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [mul_pow,sq,sq_abs,e])
  have lo : 1 ≤ |(m:ℝ)^2 - 2*(n:ℝ)^2| := by
    have u : (1:ℤ) ≤ |m^2 - 2*(n:ℤ)^2| := Int.add_one_le_of_lt (abs_pos.mpr nz)
    exact_mod_cast u
  have ss : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [show (m:ℝ)^2 - 2*(n:ℝ)^2 = (m+n*s*√2)*(m-n*s*√2) by
    rw [← sq_sub_sq,mul_pow,mul_pow,ss,sq]; ring, abs_mul] at lo
  by_contra! e
  have prod := (lt_div_iff₀ (by positivity : 0 < 5*(n:ℝ))).mp e
  have le : |(m:ℝ)+n*s*√2| ≤ n := by
    apply e.le.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h : |(m:ℝ)-n*s*√2| ≤ 5*n := by
    rw [show (m:ℝ)-n*s*√2 = m+n*s*√2 - 2*(n*s*√2) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,hs,abs_of_pos pn,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  exact prod.not_ge (lo.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))

theorem bad_quadratic {p : ℤ} {q : ℕ} {s : ℝ} (hq : 0 < q) (hs : |s| = 1) :
    (p:ℝ)/q + s*√2/(8*(q:ℝ)^2) ∈ retained ((1/40)/(q:ℝ)^2) 1 := by
  intro n hn k
  have b := quadratic_spacing (8*q*((n:ℤ)*p-k*q)) hs hn
  push_cast at b
  have pq : (0:ℝ) < q := by exact_mod_cast hq
  rw [pow_one,show (n:ℝ)*(p/q+s*√2/(8*(q:ℝ)^2))-k =
    (8*q*((n:ℝ)*p-k*q)+n*s*√2)/(8*(q:ℝ)^2) by field_simp; ring,
    abs_div,abs_of_pos (by positivity : 0 < 8*(q:ℝ)^2)]
  refine le_trans ?_ (div_le_div_of_nonneg_right b (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem bad_quadratic_small {p : ℤ} {q : ℕ} {s : ℝ} (cp : IsCoprime p (q:ℤ))
    (hs : |s| = 1) {n : ℕ} (hn : 0 < n) (lt : n < q) (k : ℤ) :
    1/(2*(q:ℝ)) ≤ |(n:ℝ)*((p:ℝ)/q + s*√2/(8*(q:ℝ)^2))-k| := by
  have nz : (n:ℤ)*p-k*q ≠ 0 := by
    intro e
    have h := cp.symm.dvd_of_dvd_mul_right (y := (n:ℤ)) ⟨k,(sub_eq_zero.mp e).trans (mul_comm _ _)⟩
    have d : q ∣ n := by exact_mod_cast h
    exact lt.not_ge (Nat.le_of_dvd hn d)
  have lo : 1 ≤ |(n:ℝ)*p-k*q| := by
    have u : (1:ℤ) ≤ |(n:ℤ)*p-k*q| := Int.add_one_le_of_lt (abs_pos.mpr nz)
    exact_mod_cast u
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have nl : (n:ℝ) < q := by exact_mod_cast lt
  have pq := pn.trans nl
  have small : |(n:ℝ)*s*√2/(8*q)| ≤ 1/2 := by
    rw [abs_div,abs_mul,abs_mul,hs,abs_of_pos pn,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by positivity : 0 < 8*(q:ℝ)), div_le_iff₀ (by positivity)]
    have rt : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  rw [show (n:ℝ)*(p/q+s*√2/(8*(q:ℝ)^2))-k =
    ((n:ℝ)*p-k*q+n*s*√2/(8*q))/q by field_simp; ring,
    abs_div,abs_of_pos pq,show 1/(2*(q:ℝ)) = 1/2/q by field_simp]
  apply div_le_div_of_nonneg_right _ pq.le
  linarith [abs_sub_abs_le_abs_add ((n:ℝ)*p-k*q) (n*s*√2/(8*q))]

end PlasmaLean.Circular.CoilControl
