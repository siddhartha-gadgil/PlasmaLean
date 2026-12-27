/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReserve

/-! # A positive deposit allowance on all prefixes of the relativistic burn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}


/-- The event-weighted excess power is controlled on each prefix.
Both moment bounds are evaluated only at launch. -/
theorem excess_power (d : Depletion μ ν q S k u v)
    {H : X × Y → ℝ} (mH : Measurable H)
    (range : ∀ z, H z ∈ Icc (3560:ℝ) 3900)
    (mean : (∫ z, k z*(H z-3500) ∂μ.prod ν) ≤ 90 * ∫ z, k z ∂μ.prod ν)
    {c : ℝ} (second : (∫ z, k z*(H z-3500-c)^2 ∂μ.prod ν) ≤ 500 * ∫ z, k z ∂μ.prod ν)
    (hg : effective μ ν q k u v 0 ≤ 0.043) (ht : t ∈ Icc 0 S) :
    (∫ r in (0:ℝ)..t, spent μ ν q k u v H r) -
      3500 * (∫ r in (0:ℝ)..t, eventRate μ ν q k u v r) ≤
        115*t*eventRate μ ν q k u v t := by
  have iw : Integrable k (μ.prod ν) :=
    .of_bound d.kernel.aestronglyMeasurable 16.9 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.range z).1]
      exact (d.range z).2)
  obtain ⟨_,ex⟩ := rescaled_excess iw (fun z => (d.range z).1)
    (by linarith [d.average.1]) mH range mean second
  have bh (z) : ‖H z‖ ≤ 3900 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(range z).1,(range z).2]
  let Y := spent μ ν q k u v H
  let R := eventRate μ ν q k u v
  have iy (r) (hr : r ∈ Icc 0 S) :
      Integrable (fun z => H z*events k u v r z) (μ.prod ν) := by
    simpa only [mul_comm] using (event_data d hr).1.mul_bdd mH.aestronglyMeasurable
      (ae_of_all _ bh)
  have cy : ContinuousOn Y (Icc 0 S) := d.continuous_spent mH bh
  have cr : ContinuousOn R (Icc 0 S) := d.continuous_eventRate
  have cp : ContinuousOn (fun r => Y r-3500*R r) (Icc 0 S) :=
    cy.sub (continuousOn_const.mul cr)
  have e := excess_prefix d ex hg (P := fun r => 0.767*(Y r-3500*R r))
    (continuousOn_const.mul cp) (by
      intro r hr
      have a := integral_sub (iy r hr) ((event_data d hr).1.const_mul 3500)
      rw [integral_const_mul] at a
      have j : (∫ z, k z*(0.767*(H z-3500)*survive u v r z) ∂μ.prod ν) =
          0.767*((∫ z, H z*events k u v r z ∂μ.prod ν) -
            3500*(∫ z, events k u v r z ∂μ.prod ν)) := by
        rw [← a,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        unfold events survive
        ring
      rw [j]
      unfold Y R spent eventRate events
      exact le_of_eq (by ring)) ht
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have y := (cy.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  have r := (cr.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub y (r.const_mul _),
    intervalIntegral.integral_const_mul] at e
  unfold Y R at e
  linarith only [e,mul_nonneg ht.1 (rate_pos d ht).le]

/-- A faster release per birth is compatible with the nominal deposition
budget at all times. The kinetic stock decays with rate three per second. -/
theorem prefix_reserve (d : Depletion μ ν q S k u v)
    {H : X × Y → ℝ} (mH : Measurable H)
    (range : ∀ z, H z ∈ Icc (3560:ℝ) 3900)
    (mean : (∫ z, k z*(H z-3500) ∂μ.prod ν) ≤ 90 * ∫ z, k z ∂μ.prod ν)
    {c : ℝ} (second : (∫ z, k z*(H z-3500-c)^2 ∂μ.prod ν) ≤ 500 * ∫ z, k z ∂μ.prod ν)
    (hg : effective μ ν q k u v 0 ≤ 0.043)
    {W : ℝ → ℝ} (init : W 0 = 0)
    (ode : ∀ r ∈ Icc 0 S, HasDerivAt W (spent μ ν q k u v H r - 3*W r) r)
    (ht : t ∈ Icc 0 S) :
    0.0111*t ≤ 3500*(∫ r in (0:ℝ)..t, eventRate μ ν q k u v r) -
      ∫ r in (0:ℝ)..t, 3*W r := by
  have bh (z) : ‖H z‖ ≤ 3900 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(range z).1,(range z).2]
  let Y := spent μ ν q k u v H
  let R := eventRate μ ν q k u v
  have iy (r) (hr : r ∈ Icc 0 S) :
      Integrable (fun z => H z*events k u v r z) (μ.prod ν) := by
    simpa only [mul_comm] using (event_data d hr).1.mul_bdd mH.aestronglyMeasurable
      (ae_of_all _ bh)
  have cy : ContinuousOn Y (Icc 0 S) := d.continuous_spent mH bh
  have pq : 0 ≤ q/4 := by linarith [d.scale.1]
  have lo (r) (hr : r ∈ Icc 0 S) : 3560*R r ≤ Y r := by
    have e := integral_mono ((event_data d hr).1.const_mul 3560) (iy r hr) fun z =>
      mul_le_mul_of_nonneg_right (range z).1 ((event_data d hr).2 z)
    rw [integral_const_mul] at e
    change 3560*(q/4*_) ≤ q/4*_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e pq
  have e := excess_power d mH range mean second hg ht
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have y := (cy.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  have cw : ContinuousOn W (Icc 0 t) :=
    fun s hs => (ode s (sub hs)).continuousAt.continuousWithinAt
  have w := (cw.intervalIntegrable_of_Icc (μ:=volume) ht.1).const_mul (3:ℝ)
  have a : (∫ s in (0:ℝ)..t, Y s-3*W s) = W t-W 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (y.sub w)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact ode s (sub hs)
  rw [intervalIntegral.integral_sub y w,init] at a
  have stock := reserve_floor d init ode lo ht
  have rt : 0.0037 ≤ eventRate μ ν q k u v t := by
    refine le_trans ?_ (rate_floor d hg ht)
    have step := Real.exp_le_exp.mpr (by linarith [ht.2,d.duration.2] :
      (-0.43:ℝ) ≤ -0.043*t)
    linarith only [step,tangent_constants.1]
  unfold Y at a
  linarith only [stock,a,e,mul_le_mul_of_nonneg_left rt ht.1]

theorem reserve_exists (d : Depletion μ ν q S k u v)
    {H : X × Y → ℝ} (mH : Measurable H)
    (range : ∀ z, H z ∈ Icc (3560:ℝ) 3900)
    (mean : (∫ z, k z*(H z-3500) ∂μ.prod ν) ≤ 90 * ∫ z, k z ∂μ.prod ν)
    {c : ℝ} (second : (∫ z, k z*(H z-3500-c)^2 ∂μ.prod ν) ≤ 500 * ∫ z, k z ∂μ.prod ν)
    (hg : effective μ ν q k u v 0 ≤ 0.043) :
    ∃ W : ℝ → ℝ, W 0 = 0 ∧ Continuous W ∧
    (∀ r ∈ Icc 0 S, HasDerivAt W (spent μ ν q k u v H r - 3*W r) r) ∧
    ∀ t ∈ Icc 0 S, 0.0111*t ≤ 3500*(∫ r in (0:ℝ)..t, eventRate μ ν q k u v r) -
      ∫ r in (0:ℝ)..t, 3*W r := by
  have b (z) : ‖H z‖ ≤ 3900 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(range z).1,(range z).2]
  obtain ⟨W,z,cw,dw⟩ := reservoir_exists 3 d.duration.1 (d.continuous_spent mH b)
  exact ⟨W,z,cw,dw,fun _ => prefix_reserve d mH range mean second hg z dw⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
