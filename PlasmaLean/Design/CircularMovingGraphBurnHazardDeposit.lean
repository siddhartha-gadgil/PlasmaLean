/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazardMoment
public import PlasmaLean.Design.CircularMovingGraphBurnEvolution

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S s t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

/-- Stock comparison for any positive transfer clock. -/
theorem stock_comparison {W Y : ℝ → ℝ} {c a : ℝ} (pc : 0 < c) (init : W 0 = 0)
    (pt : 0 ≤ t) (ode : ∀ r ∈ Icc 0 t, HasDerivAt W (Y r - c*W r) r)
    (lo : ∀ r ∈ Icc 0 t, a ≤ Y r) :
    a/c*(1-Real.exp (-(c*t))) ≤ W t := by
  let f := fun r => Real.exp (c*r)*(W r-a/c)
  have df (r) (hr : r ∈ Icc 0 t) : HasDerivAt f (Real.exp (c*r)*(Y r-a)) r := by
    convert (((hasDerivAt_id' r).const_mul c).exp.mul ((ode r hr).sub_const (a/c))) using 1
    field_simp
    ring
  have mono : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun r hr => (df r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (df r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(df r (interior_subset hr)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (lo _ (interior_subset hr)))
  have h := mono (left_mem_Icc.mpr pt) (right_mem_Icc.mpr pt) pt
  simp only [f,init,mul_zero,Real.exp_zero,one_mul] at h
  rw [Real.exp_neg]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (c*t))
  field_simp
  field_simp at h
  linarith only [h]

theorem transfer_chord (ht : t ∈ Icc (0:ℝ) 10) :
    88.4*t ≤ 3540/4*(1-Real.exp (-(4*t))) := by
  have w := convexOn_exp.2 (Set.mem_univ (-40:ℝ)) (Set.mem_univ 0)
    (by linarith [ht.1] : 0 ≤ t/10) (by linarith [ht.2] : 0 ≤ 1-t/10) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at w
  rw [show t/10*(-40) = -(4*t) by ring] at w
  have e : Real.exp (-40) ≤ 0.001 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have m := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 40) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at m
    linarith
  linarith only [w,ht.1,mul_le_mul_of_nonneg_left e ht.1]

theorem stock_floor (d : Depletion μ ν q S k u v)
    {W Y : ℝ → ℝ} (init : W 0 = 0)
    (ode : ∀ r ∈ Icc 0 S, HasDerivAt W (Y r - 4*W r) r)
    (lo : ∀ r ∈ Icc 0 S, 3540*eventRate μ ν q k u v r ≤ Y r)
    (ht : t ∈ Icc 0 S) :
    88.4*t*eventRate μ ν q k u v t ≤ W t := by
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  refine le_trans ?_ (stock_comparison (a:=3540*eventRate μ ν q k u v t)
    (by norm_num : (0:ℝ) < 4) init ht.1 (fun _ hr => ode _ (sub hr)) ?_)
  · linarith only [mul_le_mul_of_nonneg_right (transfer_chord
      ⟨ht.1,ht.2.trans d.duration.2⟩) (rate_pos d ht).le]
  · intro r hr
    exact le_trans (mul_le_mul_of_nonneg_left
      (rate_compare d le_rfl (sub hr) ht hr.2).1 (by norm_num)) (lo r (sub hr))


/-- Full kinetic energy is transferred at rate four per second. The
availability margin comes from energy still in the fast reservoir, not a cap
on individual transfers. The two moment hypotheses are launch data. -/
theorem alpha_availability (d : Depletion μ ν q S k u v)
    {H : X × Y → ℝ} {m : ℝ}
    (ex : LaunchExcess (μ.prod ν) k (fun z => H z-3500) m)
    (birth : ∀ z, 3540 ≤ H z)
    (hg : effective μ ν q k u v 0 ≤ 0.043)
    {W : ℝ → ℝ} (init : W 0 = 0)
    (ode : ∀ r ∈ Icc 0 S, HasDerivAt W (spent μ ν q k u v H r - 4*W r) r)
    (ht : t ∈ Icc 0 S) :
    0.00074*t ≤ 3500*(∫ r in (0:ℝ)..t, eventRate μ ν q k u v r) -
      ∫ r in (0:ℝ)..t, 4*W r := by
  have mH : Measurable H := by
    convert ex.measurable.add (measurable_const (a:=(3500:ℝ))) using 1
    ext z
    simp
  have bh (z) : ‖H z‖ ≤ 3900 := by
    have e : H z-3500 ≤ 400 := (ex.excess z).2
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [birth z] : 0 ≤ H z)]
    linarith
  let Y := spent μ ν q k u v H
  let R := eventRate μ ν q k u v
  have iy (r) (hr : r ∈ Icc 0 S) :
      Integrable (fun z => H z*events k u v r z) (μ.prod ν) := by
    simpa only [mul_comm] using (event_data d hr).1.mul_bdd mH.aestronglyMeasurable
      (ae_of_all _ bh)
  have pq : 0 ≤ q/4 := by linarith [d.scale.1]
  have lo (r) (hr : r ∈ Icc 0 S) : 3540*R r ≤ Y r := by
    have e := integral_mono ((event_data d hr).1.const_mul 3540) (iy r hr) fun z =>
      mul_le_mul_of_nonneg_right (birth z) ((event_data d hr).2 z)
    rw [integral_const_mul] at e
    change 3540*(q/4*_) ≤ q/4*_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e pq
  have cy : ContinuousOn Y (Icc 0 S) := d.continuous_spent mH bh
  have cr : ContinuousOn R (Icc 0 S) := d.continuous_eventRate
  have cp : ContinuousOn (fun r => Y r-3500*R r) (Icc 0 S) :=
    cy.sub (continuousOn_const.mul cr)
  have e := excess_prefix d ex hg cp (by
    intro r hr
    have a := integral_sub (iy r hr) ((event_data d hr).1.const_mul 3500)
    rw [integral_const_mul] at a
    have j : (∫ z, k z*((H z-3500)*survive u v r z) ∂μ.prod ν) =
        (∫ z, H z*events k u v r z ∂μ.prod ν) - 3500*(∫ z, events k u v r z ∂μ.prod ν) := by
      rw [← a]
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
  have cw : ContinuousOn W (Icc 0 t) :=
    fun s hs => (ode s (sub hs)).continuousAt.continuousWithinAt
  have w := (cw.intervalIntegrable_of_Icc (μ:=volume) ht.1).const_mul (4:ℝ)
  have a : (∫ s in (0:ℝ)..t, Y s-4*W s) = W t-W 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (y.sub w)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact ode s (sub hs)
  rw [intervalIntegral.integral_sub y w,init] at a
  rw [intervalIntegral.integral_sub y (r.const_mul _),intervalIntegral.integral_const_mul] at e
  have stock := stock_floor d init ode lo ht
  have rt : 0.0037 ≤ eventRate μ ν q k u v t := by
    refine le_trans ?_ (rate_floor d hg ht)
    have step := Real.exp_le_exp.mpr (by linarith [ht.2,d.duration.2] :
      (-0.43:ℝ) ≤ -0.043*t)
    linarith only [step,tangent_constants.1]
  unfold Y at a e
  unfold R at e
  linarith only [stock,a,e,mul_le_mul_of_nonneg_left rt ht.1]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
