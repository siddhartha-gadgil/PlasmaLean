/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphBurnBoschEvent
public import PlasmaLean.Design.CircularMovingGraphBurnBoschNominal
public import PlasmaLean.Design.CircularMovingGraphBurnHazardDeposit

/-! # Launch loss in the accepted event normalization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory
open Set

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : X → ℝ} {J : Y → ℝ}

namespace Cutoff

variable (d : Cutoff μ K) (t : Cutoff ν J)
include d in
omit [IsProbabilityMeasure μ] in
private theorem tail_set : MeasurableSet {x | 199 < K x} :=
  measurableSet_lt measurable_const d.mK

include d in
omit [IsProbabilityMeasure μ] in
private theorem bad : (∫ x, {x | 199 < K x}.indicator (fun _ => (1 : ℝ)) x ∂μ) ≤ 0.00001 := by
  change (∫ x, {x | 199 < K x}.indicator (1 : X → ℝ) x ∂μ) ≤ _
  rw [integral_indicator_one d.tail_set]
  exact d.tail

theorem event_loss {f g : X × Y → ℝ} (i : Integrable f (μ.prod ν))
    (b : ∀ z, f z ≤ 16.9) (mg : Measurable g) (pg : ∀ z, 0 ≤ g z)
    (le : ∀ z, g z ≤ f z)
    (same : ∀ z, K z.1 ≤ 199 → J z.2 ≤ 199 → g z = f z)
    : (∫ z, f z ∂μ.prod ν) ≤ (∫ z, g z ∂d.law.prod t.law) + 0.00034 := by
  let F := {x | 199 < K x}.indicator (fun _ => (1:ℝ))
  let G := {x | 199 < J x}.indicator (fun _ => (1:ℝ))
  have a : Integrable F μ := (integrable_const _).indicator d.tail_set
  have c : Integrable G ν := (integrable_const _).indicator t.tail_set
  have e : Integrable (fun z => F z.1 + G z.2) (μ.prod ν) :=
    (a.comp_fst ν).add (c.comp_snd μ)
  let H := fun z : X × Y => d.c z.1 * t.c z.2 * g z
  have hp (z) : 0 ≤ H z := mul_nonneg (mul_nonneg (d.range _).1 (t.range _).1) (pg z)
  have ih : Integrable H (μ.prod ν) := by
    have md := d.mc
    have mt := t.mc
    apply Integrable.of_bound (by unfold H; fun_prop) 16.9
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z)]
    exact (mul_le_of_le_one_left (pg z)
      ((mul_le_of_le_one_right (d.range z.1).1 (t.range z.2).2).trans
        (d.range z.1).2)).trans ((le z).trans (b z))
  have cmp := integral_mono i (ih.add (e.const_mul 16.9)) (by
    intro z
    have hpz := hp z
    have bz := b z
    simp only [Pi.add_apply, F, G, Set.indicator, mem_ofPred_eq]
    split
    · split <;> linarith
    · rename_i h
      split
      · linarith
      · rename_i l
        simp [H, d.full z.1 (le_of_not_gt h), t.full z.2 (le_of_not_gt l),
          same z (le_of_not_gt h) (le_of_not_gt l)])
  simp only [Pi.add_apply, integral_add ih (e.const_mul _), integral_const_mul,
    integral_add (a.comp_fst ν) (c.comp_snd μ), integral_fun_fst F, integral_fun_snd G,
    probReal_univ, one_smul] at cmp

  have u : (∫ x, F x ∂μ) ≤ 0.00001 := d.bad
  have v : (∫ y, G y ∂ν) ≤ 0.00001 := t.bad
  rw [integral_pair]
  have dm := (mul_le_of_le_one_right d.positive.le t.mass_bound.2).trans d.mass_bound.2
  have he : (∫ z, H z ∂μ.prod ν) ≤ (∫ z, H z ∂μ.prod ν)/(d.mass*t.mass) :=
    le_div_self (integral_nonneg hp) (mul_pos d.positive t.positive) dm
  change _ ≤ (∫ z, H z ∂μ.prod ν)/(d.mass*t.mass) + _
  linarith

end Cutoff
end PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set
variable {d t T : ℝ} {k : ℝ → ℝ}

theorem event_loss (hd : 0 < d) (ht : 0 < t) (hT : T ∈ Icc 15 15.01)
    (ck : Continuous k) (bk : ∀ E, k E ∈ Icc 0 16.9) :
    let μ := (window_filter.cut hT).law
    average T k ≤ (∫ z, accepted window k d t T z ∂μ.prod μ) + 0.00034 := by
  have pt : 0 < T := by linarith [hT.1]
  let f := fun p => k (relative d t (physicalPair d t T p))
  have cf : Continuous f := by unfold f relative; fun_prop
  have i : Integrable f (standard.prod standard) :=
    .of_bound cf.measurable.aestronglyMeasurable 16.9 (ae_of_all _ fun z => by
      unfold f; rw [Real.norm_eq_abs, abs_of_nonneg (bk _).1]; exact (bk _).2)
  have eq : (∫ p, f p ∂standard.prod standard) = average T k :=
    (physical_integral hd ht pt (fun p => k (relative d t p))).trans (relative_average hd ht pt k)
  rw [← eq]
  have w := window_filter
  have cw := w.cont
  apply (w.cut hT).event_loss (w.cut hT) i (fun z => (bk _).2)
  · unfold accepted energyAt relative
    fun_prop
  · exact fun z => mul_nonneg (mul_nonneg (w.range _).1 (w.range _).1) (bk _).1
  · exact fun z => mul_le_of_le_one_left (bk _).1
      ((mul_le_of_le_one_right (w.range _).1 (w.range _).2).trans (w.range _).2)
  · intro z l r
    unfold accepted
    have x : window (energyAt T z.1) = 1 := (w.cut hT).full _ l
    have y : window (energyAt T z.2) = 1 := (w.cut hT).full _ r
    rw [x,y,one_mul,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
