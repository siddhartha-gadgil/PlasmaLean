/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCorrections

/-! # Uniform bounds for the exponential gauge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation



theorem gauge_bounds {m s : ℝ} (hm : |m| ≤ 1/2) (hs : s ≠ 0) (size : |s| ≤ 1) :
    1/4 ≤ Real.exp (s^2*m) ∧ |(1-Real.exp (s^2*m))/s^2| ≤ 2 := by
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 (sq_nonneg s)
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 (sq_nonneg s)
  have c : s^2 ≤ 1 := by nlinarith [abs_le.mp size]
  let x := s^2*m
  have lo : -s^2/2 ≤ x := by unfold x; linarith
  have hi : x ≤ s^2/2 := by unfold x; linarith
  have lb := Real.add_one_le_exp x
  have ub := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at ub
  have two : Real.exp x ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show x ≤ 1/2 by linarith) (Real.exp_pos x).le]
  change 1/4 ≤ Real.exp x ∧ |(1-Real.exp x)/s^2| ≤ 2
  refine ⟨by linarith,?_⟩
  rw [abs_div,abs_of_nonneg (sq_nonneg s),div_le_iff₀ (sq_pos_of_ne_zero hs),abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hi (Real.exp_pos x).le,
      mul_le_mul_of_nonneg_left two (sq_nonneg s),sq_nonneg s]
  · linarith [sq_nonneg s]

theorem gauge_close {τ : ℝ} (ht : τ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v w a : ℝ, |u| ≤ δ → |v| ≤ δ → |w-1| ≤ δ → |a-τ| ≤ δ →
      |(Real.exp u)⁻¹-1| ≤ 1/16 ∧ |a*Real.exp v / w - τ| ≤ |τ|/4 := by
  let f := fun x : ℝ × ℝ × ℝ × ℝ =>
    ((Real.exp x.1)⁻¹,x.2.2.2 * Real.exp x.2.1 / x.2.2.1)
  let p : ℝ × ℝ × ℝ × ℝ := (0,0,1,τ)
  have h : ContinuousAt f p := by
    unfold f p
    fun_prop (disch := norm_num [Real.exp_ne_zero])
  obtain ⟨d,hd,b⟩ := Metric.continuousAt_iff.mp h (min (1/16) (|τ|/4)) (by positivity)
  refine ⟨d/2,by positivity,?_⟩
  intro u v w a hu hv hw ha
  have hx : dist (u,v,w,a) p < d := by
    simp only [p,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have r := b hx
  simp only [f,p,Prod.dist_eq,Real.exp_zero,inv_one,mul_one,div_one,
    Real.dist_eq,max_lt_iff,lt_min_iff] at r
  exact ⟨r.1.1.le,r.2.2.le⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
