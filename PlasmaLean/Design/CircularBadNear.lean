/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadQuadratic
public import PlasmaLean.Design.CircularJumpShifts

/-! # Badly approximable windings within a fixed retained set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Real

def Bad (γ : ℝ) (x : ℝ) :=
  x ∈ retained γ 3 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ x ∈ retained (2*c) 1

theorem near_bad {a η γ s : ℝ} {p : ℤ} {q : ℕ} (ha : a ∈ retained η 3)
    (pg : 0 < γ) (lg : γ ≤ 1/40) (small : 2*γ ≤ η)
    (pq : 0 < q) (cp : IsCoprime p (q:ℤ)) (hs : |s| = 1)
    (close : |(p:ℝ)/q + s*√2/(8*(q:ℝ)^2) - a| ≤ 2/(q:ℝ)^2) :
    Bad γ ((p:ℝ)/q + s*√2/(8*(q:ℝ)^2)) := by
  let y := (p:ℝ)/q + s*√2/(8*(q:ℝ)^2)
  have hq : (0:ℝ) < q := by exact_mod_cast pq
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast pq
  have quad := bad_quadratic (p := p) pq hs
  have cap : (1/40)/(q:ℝ)^2/2 ≤ 1 := by field_simp; nlinarith
  refine ⟨?_,(1/40)/(q:ℝ)^2/2,by positivity,cap,by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  intro n hn k
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases nq : n < q
  · have bound := bad_quadratic_small cp hs hn nq k
    by_cases le : 2*γ*q ≤ (n:ℝ)^3
    · exact le_trans (by field_simp; linarith) bound
    have short : (n:ℝ)^2 ≤ 2*γ*q :=
      (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 3)).trans (lt_of_not_ge le).le
    have err : (n:ℝ)*(2/(q:ℝ)^2) ≤ γ/(n:ℝ)^3 := by
      have u := pow_le_pow_left₀ (sq_nonneg _) short 2
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (show 8*γ^2 ≤ γ by nlinarith) (sq_nonneg (q:ℝ))]
    have gap : |(n:ℝ)*a-k| ≤ |(n:ℝ)*y-k| + n*(2/(q:ℝ)^2) := by
      rw [show (n:ℝ)*a-k = (n*y-k)-n*(y-a) by ring]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul,abs_of_pos pn]
      exact mul_le_mul_of_nonneg_left close pn.le
    change γ/(n:ℝ)^3 ≤ |(n:ℝ)*y-k|
    have hh := div_le_div_of_nonneg_right small (pow_nonneg pn.le 3)
    rw [mul_div_assoc] at hh
    linarith [ha n hn k]
  refine le_trans ?_ (quad n hn k)
  have le : (q:ℝ) ≤ n := by exact_mod_cast le_of_not_gt nq
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right lg (sq_nonneg (q:ℝ))]

end PlasmaLean.Circular.CoilControl
