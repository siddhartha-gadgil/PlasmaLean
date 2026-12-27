/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeAngular

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {K T : ℝ} {A D b : ℝ → ℝ} {E : ℕ → ℝ → ℝ}

/-- The measurable comparison after angular and transverse integration.
b is the time weight 1+a. E n is the discrepancy with regularized singular
weight at the nth dyadic cutoff. -/
structure Comparison (T K : ℝ) (A D b : ℝ → ℝ) (E : ℕ → ℝ → ℝ) : Prop where
  time : 0 ≤ T
  length : T ≤ K
  big : 1 ≤ K
  ib : IntegrableOn b (Icc 0 T)
  ia : IntegrableOn A (Icc 0 T)
  ig : IntegrableOn (fun s => b s*A s) (Icc 0 T)
  idm : IntegrableOn D (Icc 0 T)
  ie : ∀ n, IntegrableOn (E n) (Icc 0 T)
  positive : ∀ᵐ s ∂volume.restrict (Icc 0 T), 1 ≤ b s ∧ 0 ≤ A s
  ordinary : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    0 ≤ D s ∧ D s ≤ K*accum (fun x => b x*A x) s
  singular : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T),
    0 ≤ E n s ∧ E n s ≤ K*scale n*accum (fun x => b x*A x) s
  cone : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T),
    A t ≤ K*(∫ s in (0:ℝ)..t, integrand A D (E n) n t s)

namespace Comparison
variable (h : Comparison T K A D b E)
include h

theorem ac : AbsolutelyContinuousOnInterval (accum (fun x => b x*A x)) 0 T :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le h.time).mpr h.ig
    ).absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le h.time]; exact left_mem_Icc.mpr h.time)

theorem integrable (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (integrand A D (E n) n t) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have m : IntegrableOn (fun s => min 1 (D s/(t-s))) (Icc 0 t) := by
    have i : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc 0 t)) := integrable_const _
    refine i.mono' (aemeasurable_const.min
      ((h.idm.mono_set sub).aemeasurable.div
        (show Continuous (fun s : ℝ => t-s) by fun_prop).aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset sub h.ordinary] with s hs ds
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (div_nonneg ds.1 (sub_nonneg.mpr hs.2)))]
    exact min_le_left _ _
  have j : IntegrableOn (fun s => A s + cutoff n) (Icc 0 t) :=
    (h.ia.mono_set sub).add (integrable_const _)
  have f : ContinuousOn (fun s => t-s) (Icc 0 t) := by fun_prop
  exact ((m.add (h.idm.mono_set sub)).add ((h.ie n).mono_set sub)).add
    (j.continuousOn_mul f isCompact_Icc)

theorem logarithmic (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    A t ≤ 6*K^3*scale n*(accum (fun x => b x*A x) t + cutoff n) := by
  have a : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ A s ∧ A s ≤ b s*A s :=
    h.positive.mono fun s hs => ⟨hs.2,le_mul_of_one_le_left hs.2 hs.1⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.cone n] with t ht ct
  have r := interval_cost h.big h.length h.ig n a h.ordinary
    ((h.singular n).mono fun _ m => m.2) ht (h.integrable n t ht)
  exact (ct.trans (mul_le_mul_of_nonneg_left r (zero_le_one.trans h.big))).trans_eq (by ring)

theorem zero : ∀ t ∈ Icc 0 T, accum (fun x => b x*A x) t = 0 := by
  have k := zero_lt_one.trans_le h.big
  have m : IntegrableOn (fun s => 6*K^3*b s) (Icc 0 T) := h.ib.const_mul _
  have p : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ b s :=
    h.positive.mono fun _ hs => zero_le_one.trans hs.1
  apply osgood h.ig m (h.positive.mono fun _ hs => mul_nonneg (zero_le_one.trans hs.1) hs.2)
    (p.mono fun _ hs => mul_nonneg (by positivity) hs)
  intro n
  filter_upwards [h.logarithmic n,p] with s hs ps
  exact (mul_le_mul_of_nonneg_left hs ps).trans_eq (by ring)

end Comparison

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
