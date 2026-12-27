/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainError

/-! # The momentum smoothing error integrated over all cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {η ε L C : ℝ} {v : ℝ → ℝ} {F : Y → ℝ}

def errors (η : ℝ) (F : Y → ℝ) (z : ℝ) := error η (fun x => F (z,x))

theorem errors_nonneg (p : 0 < η) (F : Y → ℝ) (z : ℝ) : 0 ≤ errors η F z :=
  error_nonneg p _

private theorem spatial_integrable (a : Variation.Slot L C F) {h : Space} (u : ‖h‖ ≤ 1) :
    Integrable (fun z => beta z * shiftCost (fun x => F (z,x)) h) := by
  have t : ‖((0:ℝ),-h)‖ ≤ 1 := by simpa [Prod.norm_def] using u
  have j : Integrable (fun y : Y => beta y.1 * |F (y+((0:ℝ),-h))-F y|)
      ((volume : Measure ℝ).prod volume) := a.unweighted_integrable t
  simpa only [Prod.mk_add_mk,add_zero,← sub_eq_add_neg,integral_const_mul,
    shiftCost,Real.norm_eq_abs] using j.integral_prod_left

theorem errors_integrated (a : Variation.Slot L C F) (m : Variation.Weight ε v)
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) :
    Integrable (fun z => beta z * errors η F z) ∧
    (∫ z, beta z * errors η F z) ≤ (∫ h, cost η h) *
      (Variation.loss L * (Variation.slope * η * Variation.A η v F)) := by
  let W (z : ℝ) (h : Space) := beta z * (cost η h * shiftCost (fun x => F (z,x)) h)
  have mw : Measurable (Function.uncurry W) :=
    (beta_smooth.continuous.measurable.comp measurable_fst).mul
      (((cost_cont η).measurable.comp measurable_snd).mul (shiftCost_meas
        (F:=fun z x => F (z,x)) a.meas))
  have n (z : ℝ) (h : Space) : 0 ≤ W z h := mul_nonneg (beta_pos _).le
    (mul_nonneg (cost_nonneg p _) (shiftCost_nonneg _ _))
  have i (h : Space) : Integrable (fun z => W z h) := by
    rcases le_or_gt ‖h‖ η with t|t
    · simp only [W,mul_left_comm (beta _) (cost η h)]
      exact (spatial_integrable a (t.trans (q.trans l))).const_mul _
    simp [W,cost_off p _ t]
  let B := Variation.loss L * (Variation.slope * η * Variation.A η v F)
  have b (h : Space) : (∫ z, W z h) ≤ cost η h * B := by
    rcases le_or_gt ‖h‖ η with t|t
    · simp only [W,mul_left_comm (beta _) (cost η h),integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (cost_nonneg p _)
      simpa only [shiftCost,Real.norm_eq_abs,sub_eq_add_neg] using
        a.momentum m p q l (s:=-h) ((norm_neg _).le.trans t)
    simp [W,cost_off p _ t]
  have j : Integrable (Function.uncurry W) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' mw.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ i,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (n _ _)]
    apply ((cost_int p).mul_const B).mono'
      (mw.stronglyMeasurable.integral_prod_left' (μ:=volume)).aestronglyMeasurable
    filter_upwards with h
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun z => n z h)]
    exact b h
  have e (z : ℝ) : beta z * errors η F z = ∫ h, W z h := (integral_const_mul _ _).symm
  simp_rw [e]
  refine ⟨j.integral_prod_left,?_⟩
  rw [integral_integral_swap j,← integral_mul_const]
  exact integral_mono j.integral_prod_right ((cost_int p).mul_const _) b

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
