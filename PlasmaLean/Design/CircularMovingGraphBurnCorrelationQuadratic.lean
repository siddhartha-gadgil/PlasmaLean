/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelation

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


theorem standard_inner_zero (x : Space) : (∫ y, ⟪x,y⟫ ∂standard) = 0 := by
  have e := mix_integral (a := -1) (b := 0) (by norm_num)
    (f := fun y => ⟪x,y⟫) (by fun_prop)
  have h := mix_integral (a := 1) (b := 0) (by norm_num)
    (f := fun y => ⟪x,y⟫) (by fun_prop)
  simp only [zero_smul,add_zero,neg_smul,one_smul,inner_neg_right,integral_neg] at e h
  linarith

theorem standard_norm_sq : (∫ y : Space, ‖y‖^2 ∂standard) = 3/2 := by
  simpa [energyAt] using energy_mean 1

theorem mixMean_quadratic {t : ℝ} (ht : t^2 ≤ 1) (x : Space) :
    mixMean t (fun y => ‖y‖^2-3/2) x = t^2*(‖x‖^2-3/2) := by
  have hn : Integrable (fun y : Space => ‖y‖^2) standard :=
    Integrable.of_integral_ne_zero (by rw [standard_norm_sq]; norm_num)
  have hi : Integrable (fun y => ⟪x,y⟫) standard := by
    refine ((hn.add (integrable_const (1:ℝ))).const_mul ‖x‖).mono' (by fun_prop) ?_
    filter_upwards with y
    apply (norm_inner_le_norm x y).trans
    exact mul_le_mul_of_nonneg_left (by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖y‖-1)]) (norm_nonneg x)
  have e (y : Space) :
      ‖t • x + √(1-t^2) • y‖^2 - 3/2 =
        (t^2 * ‖x‖^2 - 3/2) + (2*t*√(1-t^2)) * ⟪x,y⟫ + (1-t^2)*‖y‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq_sqrt (sub_nonneg.mpr ht)]
    ring
  unfold mixMean
  simp_rw [e]
  have hu : Integrable (fun y => t^2 * ‖x‖^2 - 3/2 + (2*t*√(1-t^2)) * ⟪x,y⟫) standard :=
    (integrable_const _).add (hi.const_mul _)
  rw [integral_add hu (hn.const_mul _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,standard_inner_zero,standard_norm_sq,integral_const,
    probReal_univ,one_smul]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
