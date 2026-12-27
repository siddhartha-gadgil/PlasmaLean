/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnGaussianMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Explicit gamma tails above the incident energy cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

theorem exp_tail : exp (-13.25) < 0.00000182 := by
  have a := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.718 by norm_num)
    (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 13
  have b : 1.25 ≤ exp 0.25 := by linarith [add_one_le_exp (0.25:ℝ)]
  have c := mul_le_mul a b (by norm_num) (by positivity)
  rw [← exp_natCast_mul,← exp_add,show (13:ℕ)*(1:ℝ)+0.25=13.25 by norm_num] at c
  rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith

def major (y : ℝ) := exp (-0.16*13.25) * exp (-0.84*y)

theorem major_integral :
    IntegrableOn major (Ioi 13.25) ∧ (∫ y in Ioi 13.25, major y) < 0.0000022 := by
  have a : (-0.84:ℝ) < 0 := by norm_num
  unfold major
  refine ⟨(integrableOn_exp_mul_Ioi a _).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi a,← mul_div_assoc,mul_neg,
    ← exp_add,show (-0.16:ℝ)*13.25 + -0.84*13.25 = -13.25 by norm_num]
  rw [div_lt_iff_of_neg a]
  linarith [exp_tail]

theorem gamma_major {y T : ℝ} (h : 13.25 ≤ y) (ht : T ≤ 15.01) :
    gammaWeight y ≤ 4.5*major y ∧ gammaWeight y*(T*y) ≤ 1000*major y := by
  let z := exp (0.08*(y-13.25))
  have hz : 1 ≤ z := Real.one_le_exp_iff.mpr (by linarith)
  have hy : 0 ≤ y := by linarith
  have a : y ≤ 13.25*z := by
    unfold z
    linarith [add_one_le_exp (0.08*(y-13.25))]
  have b : √y ≤ 3.7*z := by
    nlinarith [Real.sq_sqrt hy,Real.sqrt_nonneg y]
  have p : 2/√π ≤ 1.16 := by
    rw [div_le_iff₀ (sqrt_pos.mpr pi_pos)]
    nlinarith [Real.sq_sqrt pi_pos.le,pi_gt_three,sqrt_nonneg π]
  have q := mul_le_mul p b (sqrt_nonneg _) (by norm_num)
  have r : major y = z*z*exp (-y) := by
    unfold major z
    simp_rw [← exp_add]
    congr 1
    ring
  unfold gammaWeight
  rw [r]
  constructor
  · have e : 2/√π * √y ≤ 4.5*(z*z) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right e (exp_pos (-y)).le]
  · have g : 2/√π * √y * (T*y) ≤ 1000*(z*z) := by
      nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ z by linarith),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hy)
          (show 0 ≤ 2/√π*√y by positivity),mul_le_mul_of_nonneg_right q hy]
    linarith [mul_le_mul_of_nonneg_right g (exp_pos (-y)).le]

theorem gamma_pos {y : ℝ} (hy : 0 < y) : 0 < gammaWeight y := by
  unfold gammaWeight
  positivity

theorem full_tails {T : ℝ} (ht : T ≤ 15.01) (pt : 0 < T) :
    (∫ y in Ioi (0:ℝ), gammaWeight y*(if 199 < T*y then 1 else 0)) < 0.00001 ∧
    (∫ y in Ioi (0:ℝ), gammaWeight y*(if 199 < T*y then T*y else 0)) < 0.003 := by
  let g := (Ioi 13.25).indicator major
  have i : Integrable g (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 major_integral.1).integrableOn
  have e : (∫ y in Ioi (0:ℝ), g y) < 0.0000022 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 13.25))]
    exact major_integral.2
  have mono (b : ℝ) (f : ℝ → ℝ) (mf : Measurable f)
      (h : ∀ y > 0, 0 ≤ f y ∧ f y ≤ b*g y) :
      (∫ y in Ioi (0:ℝ), f y) ≤ b * ∫ y in Ioi (0:ℝ), g y := by
    have a : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ f y ∧ f y ≤ b*g y :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => h y hy)
    rw [← integral_const_mul]
    refine integral_mono_ae ((i.const_mul b).mono' mf.aestronglyMeasurable ?_)
      (i.const_mul b) (a.mono fun _ y => y.2)
    filter_upwards [a] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact hy.2
  have mg : Measurable gammaWeight := by unfold gammaWeight; fun_prop
  constructor
  · refine lt_of_le_of_lt (mono 4.5 _ (mg.mul (Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) (by fun_prop) measurable_const)) ?_) (by linarith)
    intro y hy
    split
    · rename_i h
      have p : 13.25 < y := by nlinarith
      rw [mul_one,show g y = major y from indicator_of_mem p _]
      exact ⟨(gamma_pos hy).le,(gamma_major p.le ht).1⟩
    · rw [mul_zero]
      exact ⟨le_rfl,mul_nonneg (by norm_num)
        (indicator_nonneg (fun _ _ => by unfold major; positivity) _)⟩
  · refine lt_of_le_of_lt (mono 1000 _ (mg.mul (Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) (by fun_prop) measurable_const)) ?_) (by linarith)
    intro y hy
    split
    · rename_i h
      have p : 13.25 < y := by nlinarith
      rw [show g y = major y from indicator_of_mem p _]
      exact ⟨mul_nonneg (gamma_pos hy).le (by positivity),(gamma_major p.le ht).2⟩
    · rw [mul_zero]
      exact ⟨le_rfl,mul_nonneg (by norm_num)
        (indicator_nonneg (fun _ _ => by unfold major; positivity) _)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
