/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainKernel

/-! # Integrated error of the momentum regularization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {η C B : ℝ} {f : Space → ℝ}

def shiftCost (f : Space → ℝ) (h : Space) := ∫ x, ‖f (x-h)-f x‖

def error (η : ℝ) (f : Space → ℝ) := ∫ h, cost η h * shiftCost f h

theorem shiftCost_nonneg (f : Space → ℝ) (h : Space) : 0 ≤ shiftCost f h :=
  integral_nonneg fun _ => norm_nonneg _

theorem error_nonneg (p : 0 < η) (f : Space → ℝ) : 0 ≤ error η f :=
  integral_nonneg fun _ => mul_nonneg (cost_nonneg p _) (shiftCost_nonneg _ _)

theorem shiftCost_meas {X : Type*} [MeasurableSpace X] {F : X → Space → ℝ}
    (m : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun z => shiftCost (F z))) := by
  let H (z : X × Space) (x : Space) := ‖F z.1 (x-z.2)-F z.1 x‖
  have c : Measurable (Function.uncurry H) :=
    ((m.comp (measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd))).sub
      (m.comp (measurable_fst.fst.prodMk measurable_snd))).norm
  exact c.stronglyMeasurable.integral_prod_right.measurable

theorem shiftCost_bound (i : Integrable f) (h : Space) :
    shiftCost f h ≤ normOne volume f + normOne volume f := by
  have j := i.comp_sub_right h
  apply le_trans (integral_mono ((j.sub i).norm) (j.norm.add i.norm)
    (fun x => norm_sub_le _ _))
  simp only [Pi.add_apply]
  rw [integral_add j.norm i.norm,integral_sub_right_eq_self (fun x => ‖f x‖)]
  exact le_rfl

theorem difference_int (m : Measurable f) (i : Integrable f) (p : 0 < η) :
    Integrable (Function.uncurry (difference η f))
      ((volume : Measure Space).prod volume) := by
  have a : Measurable (Function.uncurry (difference η f)) :=
    ((cost_cont η).measurable.comp measurable_snd).mul
      ((m.comp (measurable_fst.sub measurable_snd)).sub (m.comp measurable_fst)).norm
  apply (integrable_prod_iff' a.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun h => (((i.comp_sub_right h).sub i).norm).const_mul (cost η h)
  have u := a.stronglyMeasurable.integral_prod_left' (μ:=volume)
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (diff_nonneg p _ _ _)]
  apply ((cost_int p).mul_const (normOne volume f + normOne volume f)).mono'
    u.aestronglyMeasurable
  filter_upwards with h
  simp only [Function.uncurry_apply_pair]
  rw [Real.norm_of_nonneg (integral_nonneg fun x => diff_nonneg p f x h)]
  unfold difference
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shiftCost_bound i h) (cost_nonneg p _)

theorem Fuel.error_bound (a : Fuel C B f) (p : 0 < η) :
    normOne volume (f-smear η f) ≤ error η f ∧
      η * fuelVariation (smear η f) ≤ error η f := by
  have j := difference_int a.meas a.finite p
  have u : (∫ x, ∫ h, difference η f x h) = error η f := by
    rw [integral_integral_swap j]
    unfold error difference shiftCost
    simp_rw [integral_const_mul]
  rw [← u]
  have v := j.integral_prod_left
  have e := j.prod_right_ae.mono fun x hx => a.smear_cost p x hx
  constructor
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) v
      (e.mono fun _ h => h.1)
  unfold fuelVariation
  rw [← integral_const_mul]
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg p.le (norm_nonneg _)) v.integrableOn
      (ae_restrict_of_ae (e.mono fun _ h => h.2)))
  exact setIntegral_le_integral v (ae_of_all _ fun _ =>
    integral_nonneg fun _ => diff_nonneg p _ _ _)

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
