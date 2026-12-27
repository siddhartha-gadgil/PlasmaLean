/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationBound

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


open PlasmaLean.Circular.Construction.Flow.Persist.Burn

private theorem standard_neg {g : Space → ℝ} (mg : Measurable g) :
    (∫ y, g (-y) ∂standard) = ∫ y, g y ∂standard := by
  have e := mix_integral (a := -1) (b := 0) (by norm_num) mg
  have h := mix_integral (a := 1) (b := 0) (by norm_num)
    (f := fun y => g (-y)) (by fun_prop)
  simp only [zero_smul,add_zero,neg_smul,one_smul] at e h
  exact h.symm.trans e

private theorem cut_bound {K : Space → ℝ} (d : Cutoff standard K)
    {g G : Space → ℝ} (i : Integrable G standard)
    (h : ∀ᵐ x ∂standard, 0 ≤ g x ∧ g x ≤ G x) :
    (∫ x, g x ∂d.law) ≤ (∫ x, G x ∂standard)/d.mass := by
  rw [d.integral_law]
  apply div_le_div_of_nonneg_right _ d.positive.le
  refine integral_mono_of_nonneg ?_ i ?_
  · filter_upwards [h] with x hx
    exact mul_nonneg (d.range x).1 hx.1
  · filter_upwards [h] with x hx
    exact (mul_le_of_le_one_left hx.1 (d.range x).2).trans hx.2

theorem conditional_square {K : Space → ℝ} (d : Cutoff standard K)
    {f : Space → ℝ} (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    {k : Space × Space → ℝ} {a b : ℝ} (u : a^2+b^2=1) (pb : 0 ≤ b)
    (dom : ∀ x y, 0 ≤ k (x,y) ∧ k (x,y) ≤ f (a • x - b • y)) :
    (∫ x, (∫ y, k (x,y) ∂d.law)^2 ∂d.law) ≤ correlation f (a^2) / d.mass^3 := by
  have ht : a^2 ≤ 1 := by linarith [sq_nonneg b]
  have eb : √(1-a^2) = b := by rw [show 1-a^2=b^2 by linarith,sqrt_sq pb]
  have i := ((memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr sf).integrable (by norm_num)
  have iy := (mix_preserves (a:=a) (b:=-b) (by rw [neg_sq]; exact u)).integrable_comp_of_integrable i
  have g := (mixMean_sq mf sf ht).div_const (d.mass^2)
  have h : ∀ᵐ x ∂standard, 0 ≤ (∫ y, k (x,y) ∂d.law)^2 ∧
      (∫ y, k (x,y) ∂d.law)^2 ≤ mixMean a f x^2 / d.mass^2 := by
    filter_upwards [iy.prod_right_ae] with x hx
    have hxy : Integrable (fun y => f (a • x - b • y)) standard := by
      simpa only [Function.comp_apply,neg_smul,sub_eq_add_neg] using hx
    have s := cut_bound d hxy (ae_of_all _ (dom x))
    have r : (∫ y, f (a • x - b • y) ∂standard) = mixMean a f x := by
      unfold mixMean
      rw [eb,← standard_neg (g := fun y => f (a • x + b • y)) (by fun_prop)]
      simp only [smul_neg,sub_eq_add_neg]
    rw [r] at s
    refine ⟨sq_nonneg _,?_⟩
    rw [← div_pow]
    exact pow_le_pow_left₀ (integral_nonneg fun y => (dom x y).1) s 2
  have r := cut_bound d g h
  rw [integral_div,← correlation_square_mean mf sf ht,div_div,← pow_succ] at r
  exact r

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
