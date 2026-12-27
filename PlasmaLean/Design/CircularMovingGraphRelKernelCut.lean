/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelGaussian

/-! # Accepted relativistic moments under the calibrated cut law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

/-- The loss from two uses of the same selection, first in the cut law and then
in the reaction channel, is bounded by twice the first-order selection deficit. -/
theorem deficit (hc : c ∈ Icc 52000 52002) (pt : 0 < θ) (p : Space × Space) :
    minus θ p ≤ selection θ p*kernel c θ p + 33.8*(1-selection θ p) := by
  have l : selection θ p*minus θ p ≤ kernel c θ p := (weighted_sandwich hc pt p).1
  obtain ⟨v,w⟩ := selection_range θ p
  obtain ⟨⟨a,u⟩,m⟩ := (steps θ).2.2 p
  have b : minus θ p ≤ 16.9 := (u.trans m).trans (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left l v,
    mul_nonneg (sq_nonneg (1-selection θ p)) a,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr w)]

/-- Integrable joint selection factor. -/
theorem select_int (θ : ℝ) : Integrable (selection θ) (standard.prod standard) := by
  have mw := window_filter.cont
  refine Integrable.of_bound (by unfold selection energyAt; fun_prop) 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (selection_range θ z).1]
  exact (selection_range θ z).2

/-- Lower accepted mean with the same window in the launch and reaction. -/
theorem lower_mean (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    2.549 < ∫ p, kernel c θ p ∂(law ht).prod (law ht) := by
  let d := window_filter.cut ht
  let μ := standard.prod standard
  have pt : 0 < θ := by linarith only [ht.1]
  have b := (physical_bound hc pt).2
  have j : Integrable (fun p => selection θ p*kernel c θ p) μ := by
    have m := (kernel_measurable c θ).aestronglyMeasurable (μ := μ)
    apply (select_int θ).mul_bdd m (c := 16.9)
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (b p).1]
    exact (b p).2
  have si : Integrable (selection θ) μ := select_int θ
  have r : Integrable (fun p => 1-selection θ p) μ := (integrable_const _).sub (select_int θ)
  have h := integral_mono (step_int θ μ).1 (j.add (r.const_mul 33.8)) (deficit hc pt)
  simp only [Pi.add_apply,integral_add j (r.const_mul _),integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) si,integral_const,probReal_univ,one_smul] at h
  have s : (∫ p, selection θ p ∂μ) = d.mass*d.mass :=
    integral_prod_mul (μ := standard) (ν := standard) d.c d.c
  have m := mul_le_mul d.mass_bound.1 d.mass_bound.1 (by norm_num) d.positive.le
  have n := (mul_le_of_le_one_right d.positive.le d.mass_bound.2).trans d.mass_bound.2
  have g : 2.550009 < ∫ p, minus θ p ∂μ := (gaussian ht).2.1
  rw [law,d.integral_pair d,lt_div_iff₀ (mul_pos d.positive d.positive)]
  change 2.549*(d.mass*d.mass) < ∫ p, selection θ p * kernel c θ p ∂μ
  linarith only [g,s,h,m,n]

/-- Upper moments cost at most the reciprocal of the two launch normalizers.
The loss bound uses actual quadratic energy, before applying any cap. -/
theorem cut (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    let μ := (law ht).prod (law ht)
    (∫ p, kernel c θ p ∂μ) ∈ Ioo (2.549:ℝ) 2.607 ∧
    (∫ p, kernel c θ p ^ 2 ∂μ) < 25.511 ∧
    (∫ p, kernel c θ p * X θ p ∂μ) < 181 := by
  let d := window_filter.cut ht
  have pt : 0 < θ := by linarith only [ht.1]
  have nn (p) : 0 ≤ kernel c θ p := (sandwich hc pt p).1
  have le (p) : kernel c θ p ≤ plus θ p := (sandwich hc pt p).2.1
  have pb (p) : ‖plus θ p‖ ≤ 16.8999999999 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ((nn p).trans (le p))]
    exact ((steps θ).2.2 p).2
  have i := (step_int θ (standard.prod standard)).2
  have b : ∀ᵐ p ∂standard.prod standard, ‖plus θ p‖ ≤ 16.8999999999 := ae_of_all _ pb
  have j : Integrable (fun p => plus θ p ^ 2) (standard.prod standard) := by
    simpa only [sq] using i.mul_bdd i.aestronglyMeasurable b
  have e : Integrable (energyAt θ) standard := by
    by_contra h
    have eq := energy_mean θ
    rw [integral_undef h] at eq
    linarith only [pt,eq]
  have ix : Integrable (X θ) (standard.prod standard) :=
    (e.comp_fst standard).add (e.comp_snd standard)
  have k := ix.bdd_mul i.aestronglyMeasurable b
  have xp (p) : 0 ≤ X θ p := by unfold X energyAt; positivity
  obtain ⟨_,_,_,u,s,f,_⟩ := gaussian ht
  exact ⟨⟨lower_mean hc ht,(d.pair_upper d i nn le (by norm_num) u.le).trans_lt (by norm_num)⟩,
    (d.pair_upper d j (fun p => sq_nonneg (kernel c θ p))
      (fun p => pow_le_pow_left₀ (nn p) (le p) 2) (by norm_num) s.le).trans_lt (by norm_num),
    (d.pair_upper d k (fun p => mul_nonneg (nn p) (xp p))
      (fun p => mul_le_mul_of_nonneg_right (le p) (xp p)) (by norm_num) f.le).trans_lt
        (by norm_num)⟩

/-- One and the same calibrated law and kernel deliver all these bounds.
The scale is common to the entire allowed Bosch coefficient interval. -/
theorem calibrated :
    ∃ θ, ∃ ht : θ ∈ Icc (15:ℝ) 15.01,
      PlasmaLean.Circular.Construction.Flow.Persist.Burn.Launch (law ht) (capped θ) ∧
      ∀ c ∈ Icc (52000:ℝ) 52002,
        Measurable (kernel c θ) ∧ (∀ p, kernel c θ p ∈ Icc (0:ℝ) 16.9) ∧
        (∫ p, kernel c θ p ∂(law ht).prod (law ht)) ∈ Ioo (2.549:ℝ) 2.607 ∧
        (∫ p, kernel c θ p ^ 2 ∂(law ht).prod (law ht)) < 25.511 ∧
        (∫ p, kernel c θ p * X θ p ∂(law ht).prod (law ht)) < 181 := by
  obtain ⟨θ,ht,l⟩ := window_launch
  have pt : 0 < θ := by linarith only [ht.1]
  exact ⟨θ,ht,l,fun c hc => ⟨kernel_measurable c θ,(physical_bound hc pt).2,cut hc ht⟩⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
