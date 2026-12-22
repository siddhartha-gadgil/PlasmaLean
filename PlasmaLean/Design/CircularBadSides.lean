/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadNear
public import PlasmaLean.Design.CircularBadApprox

/-! # Two-sided approximation with a uniform exponent-three constant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Real

theorem bad_sides {a η : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ h : ℝ, 0 < h →
      (∃ x ∈ Ioo a (a+h), Bad γ x) ∧ (∃ x ∈ Ioo (a-h) a, Bad γ x) := by
  let γ := min (1/40) (η/2)
  have pg : 0 < γ := by unfold γ; positivity
  have lg : γ ≤ 1/40 := min_le_left _ _
  have small : 2*γ ≤ η := by linarith [show γ ≤ η/2 from min_le_right _ _]
  refine ⟨γ,pg,by linarith,?_⟩
  intro h ph
  obtain ⟨N,big⟩ := exists_nat_gt (2/h)
  have size (q : ℕ) (hq : N < q) :
      0 < √2/(8*(q:ℝ)^2) ∧ √2/(8*(q:ℝ)^2) ≤ 1/(q:ℝ)^2 ∧ 2/(q:ℝ)^2 < h := by
    have pq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.zero_lt_of_lt hq
    refine ⟨by positivity,?_,?_⟩
    · field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_lt_iff₀ (by positivity : 0 < (q:ℝ)^2)).mpr
    have l : (N:ℝ) < q := by exact_mod_cast hq
    nlinarith [(div_lt_iff₀ ph).mp big,mul_le_mul_of_nonneg_left
      (show (q:ℝ) ≤ (q:ℝ)^2 by nlinarith) ph.le]
  have irr := retained_irrational hp ha
  constructor
  · obtain ⟨p,q,hq,cp,lo,hi⟩ := approx_above irr N
    obtain ⟨pos,le,lt⟩ := size q hq
    refine ⟨_,?_,near_bad ha pg lg small (Nat.zero_lt_of_lt hq) cp
      (show |(1:ℝ)| = 1 by norm_num) ?_⟩
    · rw [one_mul]; constructor <;> linarith [show 2/(q:ℝ)^2 = 2*(1/(q:ℝ)^2) by ring]
    rw [one_mul,abs_le]; constructor <;> linarith [show 2/(q:ℝ)^2 = 2*(1/(q:ℝ)^2) by ring]
  obtain ⟨p,q,hq,cp,lo,hi⟩ := approx_below irr N
  obtain ⟨pos,le,lt⟩ := size q hq
  refine ⟨_,?_,near_bad ha pg lg small (Nat.zero_lt_of_lt hq) cp
    (show |(-1:ℝ)| = 1 by norm_num) ?_⟩
  · rw [neg_one_mul,neg_div]; constructor <;> linarith [show 2/(q:ℝ)^2 = 2*(1/(q:ℝ)^2) by ring]
  rw [neg_one_mul,neg_div,abs_le]; constructor <;> linarith [show 2/(q:ℝ)^2 = 2*(1/(q:ℝ)^2) by ring]

end PlasmaLean.Circular.CoilControl
