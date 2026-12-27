/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnEnergy
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Passing panel bounds to truncated launch laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory
open Set

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : X → ℝ} {J : Y → ℝ}

/-- The retained fraction is one below the tail threshold. The energy can
be capped at 200 on the discarded region. -/
structure Cutoff (μ : Measure X) (K : X → ℝ) where
  c : X → ℝ
  mc : Measurable c
  mK : Measurable K
  range : ∀ x, c x ∈ Icc 0 1
  full : ∀ x, K x ≤ 199 → c x = 1
  tail : μ.real {x | 199 < K x} ≤ 0.00001

namespace Cutoff

variable (d : Cutoff μ K) (t : Cutoff ν J)

/-- Unnormalized retained mass. -/
def mass := ∫ x, d.c x ∂μ

/-- Normalized launch probability. -/
def law := μ.withDensity fun x => ENNReal.ofReal (d.c x / d.mass)

private theorem ic : Integrable d.c μ :=
  .of_bound d.mc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (d.range x).1]; exact (d.range x).2)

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

theorem mass_bound : d.mass ∈ Icc 0.99999 1 := by
  have u := integral_mono d.ic (integrable_const (1:ℝ)) fun x => (d.range x).2
  have i := (integrable_const (μ := μ) (1:ℝ)).indicator d.tail_set
  have l := integral_mono (integrable_const (μ := μ) (1:ℝ)) (d.ic.add i) (by
    intro x
    simp only [Pi.add_apply, Set.indicator]
    split
    · linarith [(d.range x).1]
    · rename_i h
      simp [d.full x (le_of_not_gt h)])
  simp only [Pi.add_apply, integral_add d.ic i, integral_const, probReal_univ, one_smul] at l u
  unfold mass
  exact ⟨by linarith [d.bad],u⟩

theorem positive : 0 < d.mass := lt_of_lt_of_le (by norm_num) d.mass_bound.1

omit [IsProbabilityMeasure μ] in
private theorem ml : Measurable (fun x => ENNReal.ofReal (d.c x / d.mass)) :=
  (d.mc.div_const _).ennreal_ofReal

theorem integral_law (f : X → ℝ) : (∫ x, f x ∂d.law) = (∫ x, d.c x * f x ∂μ) / d.mass := by
  rw [law, integral_withDensity_eq_integral_toReal_smul d.ml
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (d.range x).1 d.positive.le), smul_eq_mul, div_mul_eq_mul_div]

instance probability : IsProbabilityMeasure d.law := by
  rw [isProbabilityMeasure_iff_real]
  have h := d.integral_law (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  exact h.trans (div_self d.positive.ne')


theorem integral_pair (f : X × Y → ℝ) :
    (∫ z, f z ∂d.law.prod t.law) =
      (∫ z, d.c z.1 * t.c z.2 * f z ∂μ.prod ν) / (d.mass * t.mass) := by
  rw [law, law, prod_withDensity d.ml t.ml,
    integral_withDensity_eq_integral_toReal_smul (by have := d.mc; have := t.mc; fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (d.range _).1 d.positive.le),
    ENNReal.toReal_ofReal (div_nonneg (t.range _).1 t.positive.le), smul_eq_mul,
    div_mul_div_comm, div_mul_eq_mul_div]

theorem pair_upper {f g : X × Y → ℝ} (i : Integrable f (μ.prod ν))
    (pg : ∀ z, 0 ≤ g z) (le : ∀ z, g z ≤ f z) {B : ℝ} (pB : 0 ≤ B)
    (bd : (∫ z, f z ∂μ.prod ν) ≤ B) :
    (∫ z, g z ∂d.law.prod t.law) ≤ B / (0.99999*0.99999) := by
  rw [integral_pair]
  refine div_le_div₀ pB ?_ (by norm_num) (mul_le_mul d.mass_bound.1 t.mass_bound.1
    (by norm_num) d.positive.le)
  refine le_trans ?_ bd
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => mul_nonneg
    (mul_nonneg (d.range z.1).1 (t.range z.2).1) (pg z)) i
  filter_upwards with z
  exact (mul_le_mul_of_nonneg_left (le z) (mul_nonneg (d.range _).1 (t.range _).1)).trans
    (mul_le_of_le_one_left ((pg z).trans (le z)) ((mul_le_of_le_one_right (d.range z.1).1 (t.range z.2).2).trans (d.range _).2))

private theorem lower {f g : X × Y → ℝ} (i : Integrable f (μ.prod ν))
    (b : ∀ z, f z ≤ 16.9) (mg : Measurable g) (pg : ∀ z, 0 ≤ g z)
    (le : ∀ z, g z ≤ f z)
    (same : ∀ z, K z.1 ≤ 199 → J z.2 ≤ 199 → g z = f z)
    (lo : 2.541 ≤ ∫ z, f z ∂μ.prod ν) :
    2.54 ≤ ∫ z, g z ∂d.law.prod t.law := by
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
  rw [integral_pair, le_div_iff₀ (mul_pos d.positive t.positive)]
  have dm := (mul_le_of_le_one_right d.positive.le t.mass_bound.2).trans d.mass_bound.2
  change _ ≤ ∫ z, H z ∂μ.prod ν
  have u : (∫ x, F x ∂μ) ≤ 0.00001 := d.bad
  have v : (∫ y, G y ∂ν) ≤ 0.00001 := t.bad
  linarith

/-- Transfer panel estimates from the uncut kernel f to the accepted kernel g.
Ion acceptance can be any further attenuation outside the two good sets. -/
theorem moments {f g : X × Y → ℝ} (mf : Measurable f) (mg : Measurable g)
    (b : ∀ z, f z ≤ 16.9) (pg : ∀ z, 0 ≤ g z) (le : ∀ z, g z ≤ f z)
    (same : ∀ z, K z.1 ≤ 199 → J z.2 ≤ 199 → g z = f z)
    (pk : ∀ x, 0 ≤ K x) (pj : ∀ y, 0 ≤ J y)
    (i : Integrable (fun z => (K z.1 + J z.2) * f z) (μ.prod ν))
    (lo : 2.541 ≤ ∫ z, f z ∂μ.prod ν) (hi : (∫ z, f z ∂μ.prod ν) ≤ 2.701)
    (sqb : (∫ z, f z ^ 2 ∂μ.prod ν) ≤ 26.96)
    (loss : (∫ z, (K z.1 + J z.2) * f z ∂μ.prod ν) ≤ 190.5) :
    (∀ z, g z ∈ Icc 0 16.9) ∧
    (∫ z, g z ∂d.law.prod t.law) ∈ Ico 2.54 2.71 ∧
    (∫ z, g z ^ 2 ∂d.law.prod t.law) ≤ 27 ∧
    (∫ z, (K z.1 + J z.2) * g z ∂d.law.prod t.law) ≤ 191 := by
  have bound (z) : ‖f z‖ ≤ 16.9 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((pg z).trans (le z))]
    exact b z
  have fi : Integrable f (μ.prod ν) :=
    .of_bound mf.aestronglyMeasurable _ (Filter.Eventually.of_forall bound)
  have fs : Integrable (fun z => f z ^ 2) (μ.prod ν) := by
    simpa only [sq] using fi.mul_bdd fi.aestronglyMeasurable (Filter.Eventually.of_forall bound)
  exact ⟨fun z => ⟨pg z, (le z).trans (b z)⟩,
    ⟨d.lower t fi b mg pg le same lo,
    (d.pair_upper t fi pg le (by norm_num) hi).trans_lt (by norm_num)⟩,
    (d.pair_upper t fs (fun z => sq_nonneg (g z))
      (fun z => pow_le_pow_left₀ (pg z) (le z) _) (by norm_num) sqb).trans (by norm_num),
    (d.pair_upper t i (fun z => mul_nonneg (add_nonneg (pk z.1) (pj z.2)) (pg z))
      (fun z => mul_le_mul_of_nonneg_left (le z) (add_nonneg (pk _) (pj _)))
      (by norm_num) loss).trans (by norm_num)⟩

/-- The calibrated cut law meets the launch variance budget, using the
full-law Gaussian second moment bound also valid after capping the energy. -/
theorem launch (window : ∀ x, K x ∈ Icc 0 200)
    (mean : (∫ x, K x ∂d.law) = 22.5)
    (bd : (∫ x, K x ^ 2 ∂μ) ≤ 15/4 * 15.01^2) : Launch d.law K := by
  have ik (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable K ρ :=
    .of_bound d.mK.aestronglyMeasurable 200 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (window x).1]; exact (window x).2)
  have isq (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable (fun x => K x^2) ρ := by
    apply Integrable.of_bound (by have := d.mK; fun_prop) (200^2)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (window x).1 (window x).2 _
  have h : (∫ x, K x ^ 2 ∂d.law) ≤ (15/4 * 15.01^2) / 0.99999 := by
    rw [integral_law]
    refine div_le_div₀ (by norm_num) (le_trans ?_ bd) (by norm_num) d.mass_bound.1
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (d.range x).1 (sq_nonneg _)) (isq μ) (Filter.Eventually.of_forall fun x =>
        mul_le_of_le_one_left (sq_nonneg _) (d.range x).2)
  refine ⟨d.mK, window, mean, ?_⟩
  have is : Integrable (fun x => K x ^ 2 - 45 * K x) d.law :=
    (isq d.law).sub ((ik d.law).const_mul _)
  simp_rw [show ∀ x, (K x - 22.5)^2 = K x^2 - 45*K x + 22.5^2 by intro x; ring]
  rw [integral_add is (integrable_const _), integral_sub (isq d.law)
    ((ik d.law).const_mul _), integral_const_mul, mean, integral_const, probReal_univ, one_smul]
  linarith

end Cutoff
end PlasmaLean.Circular.Construction.Flow.Persist.Burn
