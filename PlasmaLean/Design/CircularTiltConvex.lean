/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Quadratic control from two-sided curvature bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

private theorem tilt_mvt {f : ℝ → ℝ} {x y : ℝ} (d : DifferentiableOn ℝ f (uIcc x y)) :
    ∃ z ∈ uIcc x y, f y - f x = deriv f z * (y-x) := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [uIcc_of_le h.le] at d ⊢
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f h d.continuousOn (d.mono Ioo_subset_Icc_self)
    exact ⟨z,Ioo_subset_Icc_self hz, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm⟩
  · exact ⟨x,left_mem_uIcc,by simp⟩
  · rw [uIcc_of_ge h.le] at d ⊢
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f h d.continuousOn (d.mono Ioo_subset_Icc_self)
    refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
    linear_combination (eq_div_iff (sub_ne_zero.mpr h.ne')).mp e

theorem tilt_convex {H V : ℝ → ℝ} {m M x y : ℝ} (hm : 0 ≤ m)
    (diff : ∀ z ∈ uIcc x y, HasDerivAt H (V z) z)
    (curv : ∀ z ∈ uIcc x y, ∃ d, HasDerivAt V d z ∧ m ≤ d ∧ d ≤ M) :
    m/2*(y-x)^2 ≤ H y-H x-V x*(y-x) ∧ H y-H x-V x*(y-x) ≤ M/2*(y-x)^2 ∧
    |V y-V x| ≤ M*|y-x| := by
  have dv : DifferentiableOn ℝ V (uIcc x y) := by
    intro z hz
    obtain ⟨_,d,_⟩ := curv z hz
    exact d.differentiableAt.differentiableWithinAt
  have rem (c : ℝ) : ∃ d a : ℝ, m ≤ d ∧ d ≤ M ∧ 0 ≤ a ∧
      H y-H x-V x*(y-x) - c/2*(y-x)^2 = (d-c)*a := by
    let g := fun t => H t - V x * (t-x) - c/2*(t-x)^2
    have dg (t) (ht : t ∈ uIcc x y) : HasDerivAt g (V t - V x - c*(t-x)) t := by
      have h := (hasDerivAt_id' t).sub_const x
      convert ((diff t ht).sub (h.const_mul (V x))).sub ((h.pow 2).const_mul (c/2)) using 1
      norm_num
      ring
    obtain ⟨z,hz,eg⟩ := tilt_mvt (f := g) (x := x) (y := y)
      (fun t ht => (dg t ht).differentiableAt.differentiableWithinAt)
    have sub := uIcc_subset_uIcc (a₁ := x) left_mem_uIcc hz
    obtain ⟨w,hw,ev⟩ := tilt_mvt (dv.mono sub)
    obtain ⟨d,hd,lo,hi⟩ := curv w (sub hw)
    rw [(dg z hz).deriv, ev, hd.deriv] at eg
    refine ⟨d,(z-x)*(y-x),lo,hi,?_,?_⟩
    · rcases le_total x y with h|h
      · rw [uIcc_of_le h] at hz
        exact mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h)
      · rw [uIcc_of_ge h] at hz
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2) (sub_nonpos.mpr h)
    · unfold g at eg
      linear_combination eg
  obtain ⟨d,a,l,_,ha,el⟩ := rem m
  obtain ⟨e,b,_,u,hb,eu⟩ := rem M
  refine ⟨sub_nonneg.mp ?_,sub_nonpos.mp ?_,?_⟩
  · rw [el]
    exact mul_nonneg (sub_nonneg.mpr l) ha
  · rw [eu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) hb
  obtain ⟨z,hz,eq⟩ := tilt_mvt dv
  obtain ⟨p,dp,lp,up⟩ := curv z hz
  rw [eq,dp.deriv,abs_mul,abs_of_nonneg (hm.trans lp)]
  exact mul_le_mul_of_nonneg_right up (abs_nonneg _)

end PlasmaLean.Circular.CoilControl
