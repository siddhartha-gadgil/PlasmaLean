/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-! # Measuring first contact by time spent in a collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Occupation

open Set Filter MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Restricting the launch population and discarding stopped trajectories
can only decrease occupation of the collar under an ambient invariant flow. -/
theorem from_flow {ν : Measure X} {launch collar live : Set X} {flow : X → X}
    (mp : MeasurePreserving flow ν ν) (hc : MeasurableSet collar)
    (fin : ν collar ≠ ⊤) (sub : live ⊆ flow ⁻¹' collar) :
    (ν.restrict launch).real live ≤ ν.real collar := by
  unfold Measure.real
  apply ENNReal.toReal_mono fin
  exact (Measure.restrict_le_self live).trans ((measure_mono sub).trans
    (mp.measure_preimage hc.nullMeasurableSet).le)

/-- Fubini bound for the first-contact event. The intervals witnessing
traversal are pathwise and need not be selected measurably. -/
theorem averaged {μ : Measure X} [IsFiniteMeasure μ] {bad initial : Set X}
    {strip : Set (X × ℝ)} {H D η A : ℝ}
    (pe : 0 < η) (pd : 0 ≤ D) (ph : 0 ≤ H)
    (mb : MeasurableSet bad) (mi : MeasurableSet initial) (ms : MeasurableSet strip)
    (start : μ.real initial ≤ A*η)
    (slice : ∀ t ∈ Icc 0 H, μ.real {x | (x,t) ∈ strip} ≤ A*η)
    (cross : ∀ x ∈ bad, x ∉ initial → ∃ a b : ℝ, 0 ≤ a ∧ b ≤ H ∧
      3*η ≤ D*(b-a) ∧ ∀ t ∈ Icc a b, (x,t) ∈ strip) :
    μ.real bad ≤ A*η + D*H*A/3 := by
  let ν := μ.restrict (bad \ initial)
  let τ := volume.restrict (Icc 0 H)
  let F : X → ℝ → ℝ := fun x t => strip.indicator 1 (x,t)
  have hi : Integrable (Function.uncurry F) (ν.prod τ) :=
    (integrable_const (μ := ν.prod τ) (1 : ℝ)).indicator ms
  have lo : (∫ _ : X, 3*η ∂ν) ≤ ∫ x, D * (∫ t, F x t ∂τ) ∂ν := by
    apply integral_mono_ae (integrable_const _) (hi.integral_prod_left.const_mul D)
    filter_upwards [ae_restrict_mem (μ := μ) (mb.diff mi)] with x hx
    obtain ⟨a,b,ha,hb,dist,dwell⟩ := cross x hx.1 hx.2
    refine dist.trans (mul_le_mul_of_nonneg_left ?_ pd)
    have mh := ms.preimage (measurable_const (a := x) |>.prodMk measurable_id)
    change MeasurableSet (Prod.mk x ⁻¹' strip) at mh
    change b-a ≤ ∫ t, (Prod.mk x ⁻¹' strip).indicator 1 t ∂τ
    rw [integral_indicator_one mh]
    refine le_trans ?_ (measureReal_mono (show Icc a b ⊆ Prod.mk x ⁻¹' strip from
      fun t ht => dwell t ht))
    unfold τ
    rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_real_Icc]
    exact le_max_left _ _
  have up : (∫ t, ∫ x, F x t ∂ν ∂τ) ≤ ∫ _ : ℝ, A*η ∂τ := by
    apply integral_mono_ae hi.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H))]
      with t ht
    have mh := ms.preimage (measurable_id.prodMk (measurable_const (a := t)))
    change MeasurableSet {x | (x,t) ∈ strip} at mh
    change (∫ x, {x | (x,t) ∈ strip}.indicator 1 x ∂ν) ≤ A*η
    rw [integral_indicator_one mh]
    unfold ν
    rw [measureReal_restrict_apply mh]
    exact (measureReal_mono inter_subset_left).trans (slice t ht)
  rw [integral_const_mul D, integral_integral_swap hi, integral_const, smul_eq_mul,
    show ν.real univ = μ.real (bad \ initial) from measureReal_restrict_apply_univ _] at lo
  rw [integral_const, smul_eq_mul, show τ.real univ = H by
    unfold τ
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero, max_eq_left ph]] at up
  have far : μ.real (bad \ initial) ≤ D*H*A/3 := by
    apply le_of_mul_le_mul_right _ pe
    linarith only [lo.trans (mul_le_mul_of_nonneg_left up pd)]
  have sub : bad ⊆ initial ∪ (bad \ initial) := by grind
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add start far))

end PlasmaLean.Circular.Occupation
