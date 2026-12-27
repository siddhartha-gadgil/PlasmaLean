/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientNormal

/-! # Gradient estimates for product smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Multiplier

variable {L M h a ε : ℝ} {F : Y → ℝ} {v : ℝ → ℝ}

def lesser (h : ℝ) (v : ℝ → ℝ) (F : Y → ℝ) (y : Y) :=
  base v y * ‖momentumGrad h F y‖

def full (a h : ℝ) (v : ℝ → ℝ) (F : Y → ℝ) (x : Y) :=
  base v x * ‖productGrad a h F x‖

theorem normal_bound (f : Slot L M F) (n : ∀ y, 0 ≤ F y) (l : LocallyIntegrable F volume)
    (q : 0 < a) (p : 0 < h) (b : a ≤ 1) (w : Weight ε v)
    (x : Y) (i : Integrable (normal a (lesser h v F) x)) :
    full a h v F x ≤ exp 1 * ∫ u, normal a (lesser h v F) x u := by
  have pos (u : ℝ) : 0 ≤ normal a (lesser h v F) x u :=
    mul_nonneg (bump_nonneg q _) (mul_nonneg (w.base_nonneg _) (norm_nonneg _))
  have r := w.base_nonneg x
  unfold full
  rw [← Real.norm_of_nonneg r,← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (exp_pos _).le (integral_nonneg pos))
  intro y
  change ‖base v x * productGrad a h F x y‖ ≤ _
  rw [product_apply f n l q p,← integral_const_mul,
    ← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((i.const_mul _).mul_const _) (ae_of_all _ fun u => ?_)
  simp only [normal,lesser,norm_mul,Real.norm_of_nonneg r,
    Real.norm_of_nonneg (bump_nonneg q u)]
  by_cases j : a ≤ ‖u‖
  · simp [bump_off q j]
  have e := beta_move x.1 (-u) (show |-u| ≤ 1 by rw [abs_neg]; exact (lt_of_not_ge j).le.trans b)
  rw [← sub_eq_add_neg] at e
  have d : base v x ≤ exp 1 * base v (x-(u,0)) := by
    simp only [base,Prod.fst_sub,Prod.snd_sub,sub_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right e (w.nonneg _)
  have g := mul_le_mul d (mul_le_mul_of_nonneg_left
    ((momentumGrad h F (x.1-u,x.2)).le_opNorm y) (bump_nonneg q u))
    (mul_nonneg (bump_nonneg q _) (norm_nonneg _)) (mul_nonneg (exp_pos _).le (w.base_nonneg _))
  change base v x * (bump a u * ‖momentumGrad h F (x.1-u,x.2) y‖) ≤ _
  exact g.trans_eq (by rw [show x-(u,(0:Space)) = (x.1-u,x.2) by ext <;> simp]; ring)

theorem full_bound (f : Slot L M F) (n : ∀ y, 0 ≤ F y) (l : LocallyIntegrable F volume)
    (q : 0 < a) (p : 0 < h) (b : a ≤ 1) (w : Weight ε v)
    (m : Measurable (full a h v F)) (j : Integrable (lesser h v F)) :
    Integrable (full a h v F) ∧ (∫ y, full a h v F y) ≤ exp 1 * ∫ y, lesser h v F y := by
  obtain ⟨i,e⟩ := normal_mass q j
  have u := i.integral_prod_left.const_mul (exp 1)
  have g := i.prod_right_ae.mono fun x hx => normal_bound f n l q p b w x hx
  have k := u.mono' m.aestronglyMeasurable (g.mono fun y hy =>
    (Real.norm_of_nonneg (show 0 ≤ full a h v F y from
      mul_nonneg (w.base_nonneg _) (norm_nonneg _))).le.trans hy)
  exact ⟨k,(integral_mono_ae k u g).trans_eq (by rw [integral_const_mul]; exact congrArg _ e)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
