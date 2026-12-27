/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCell
public import PlasmaLean.Design.CircularMovingGraphBurnFuel

/-! # Evolution of the product inventories and thermal ledger -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory Set Bath.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
  {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ}

/-- The power in a bounded event observable varies continuously during the pulse. -/
theorem Depletion.continuous_spent (d : Depletion μ ν q S k u v)
    {B : ℝ} (m : Measurable H) (bd : ∀ z, ‖H z‖ ≤ B) :
    ContinuousOn (spent μ ν q k u v H) (Icc 0 S) := by
  unfold spent
  apply continuousOn_const.mul
  apply continuousOn_of_dominated (F := fun s z => H z * (k z * u s z.1 * v s z.2))
    (fun s hs => (m.mul ((d.kernel.mul ((d.du s hs).1.comp measurable_fst)).mul
      ((d.dv s hs).1.comp measurable_snd))).aestronglyMeasurable)
    _ (integrable_const (B * 16.9))
  · exact ae_of_all _ fun z s hs =>
      (continuousAt_const.mul ((continuousAt_const.mul
        (d.loss₁ s hs z.1).continuousAt).mul (d.loss₂ s hs z.2).continuousAt)).continuousWithinAt
  intro s hs
  exact ae_of_all _ fun z => by
    simp only [norm_mul]
    have l : ‖k z‖ ≤ 16.9 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (d.range z).1]
      exact (d.range z).2
    have r := mul_le_of_le_one_right (mul_nonneg (norm_nonneg (k z)) (norm_nonneg (u s z.1)))
      (d.flip.survivor_norm hs z.2)
    exact mul_le_mul (bd z) (r.trans
      ((mul_le_of_le_one_right (norm_nonneg _) (d.survivor_norm hs z.1)).trans l))
      (by positivity) ((norm_nonneg _).trans (bd z))


/-- The event rate is the special case with unit weight. -/
theorem Depletion.continuous_eventRate (d : Depletion μ ν q S k u v) :
    ContinuousOn (eventRate μ ν q k u v) (Icc 0 S) := by
  have eq : eventRate μ ν q k u v = spent μ ν q k u v (fun _ => 1) := by
    funext t
    simp only [eventRate, spent, one_mul]
  rw [eq]
  exact d.continuous_spent measurable_const (B := 1) (fun _ => by simp)

/-- The clamped forcing gives two-sided derivatives at the pulse endpoints.
On the pulse the convolution solves the original scalar inventory equation. -/
theorem reservoir_exists (a : ℝ) (p : 0 ≤ S) {F : ℝ → ℝ}
    (c : ContinuousOn F (Icc 0 S)) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ Continuous f ∧
      ∀ t ∈ Icc 0 S, HasDerivAt f (F t - a * f t) t := by
  let g := fun t : ℝ => min S (max 0 t)
  have h : Continuous (F ∘ g) := c.comp_continuous (by unfold g; fun_prop)
    (fun t => ⟨le_min p (le_max_left _ _), min_le_left _ _⟩)
  let b := fun t => Real.exp (a*t) * (F ∘ g) t
  have cb : Continuous b := by unfold b; exact Continuous.mul (by fun_prop) h
  let f := fun t => Real.exp (-(a*t)) * ∫ r in (0:ℝ)..t, b r
  have df (t) : HasDerivAt f ((F ∘ g) t - a * f t) t := by
    have db := intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 t)
      cb.stronglyMeasurable.stronglyMeasurableAtFilter cb.continuousAt
    have de := ((hasDerivAt_id' t).const_mul a).neg.exp
    convert de.mul db using 1
    simp only [f, b, Pi.neg_apply, mul_one]
    rw [← mul_assoc (Real.exp (-(a*t))) (Real.exp (a*t)), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
    ring
  refine ⟨f, by simp [f], continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt), ?_⟩
  intro t ht
  simpa only [Function.comp_apply, g, max_eq_right ht.1, min_eq_right ht.2] using df t

/-- The complete scalar cell is obtained from the two surviving fractions.
No time integrability of the reaction or energy rates is required as input. -/
theorem Depletion.exists_cell (d : Depletion μ ν q S k u v)
    (first : Launch μ K) (second : Launch ν J)
    (cost : (∫ z, (K z.1 + J z.2) * k z ∂μ.prod ν) ≤ 191)
    (daughter : Measurable H) (birth : ∀ z, H z ∈ Icc 3500 3900) :
    ∃ x, Cell μ ν q S k u v K J H x := by
  let R := eventRate μ ν q k u v
  let L := spent μ ν q k u v (fun z => K z.1 + J z.2)
  let P := spent μ ν q k u v H
  have cR : ContinuousOn R (Icc 0 S) := d.continuous_eventRate
  have cL : ContinuousOn L (Icc 0 S) := d.continuous_spent (B := 400)
    ((first.measurable.comp measurable_fst).add (second.measurable.comp measurable_snd))
    (fun z => (norm_add_le _ _).trans (by linarith [first.bound z.1, second.bound z.2]))
  have cP : ContinuousOn P (Icc 0 S) := d.continuous_spent (B := 3900) daughter
    (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(birth z).1] : 0 ≤ H z)]
      exact (birth z).2)
  obtain ⟨b,b0,_,db⟩ := reservoir_exists 0 d.duration.1 cR
  obtain ⟨lost,l0,_,dl⟩ := reservoir_exists 0 d.duration.1 cL
  obtain ⟨fast,f0,cf,df⟩ := reservoir_exists 4 d.duration.1 cR
  obtain ⟨stock,s0,_,ds⟩ := reservoir_exists 4 d.duration.1 cP
  obtain ⟨ash,a0,_,da⟩ := reservoir_exists 1 d.duration.1
    (show ContinuousOn (fun t => 4*fast t) (Icc 0 S) from (continuous_const.mul cf).continuousOn)
  let x := fun t => State.mk (b t) (fast t) (ash t) (stock t) (lost t) (R t) (P t) (L t) (100*q)
  refine ⟨x,d,first,second,cost,daughter,birth,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,⟨b0,f0,l0⟩,⟨a0,s0⟩,?_,cR.intervalIntegrable_of_Icc d.duration.1,
    cL.intervalIntegrable_of_Icc d.duration.1⟩
  intro t ht
  refine ⟨?_, ?_, df t ht, ds t ht, ?_⟩
  · simpa only [x, zero_mul, sub_zero] using db t ht
  · simpa only [x, zero_mul, sub_zero] using dl t ht
  · simpa only [x, State.J, one_mul] using da t ht

/-- Existence of the coupled fuel, inventories and controlled thermal ledger
from static inputs alone. The accepted daughter energy is a pairwise mean. -/
theorem exists_cell (scale : q ∈ Icc 0.009 0.01) (duration : S ∈ Icc 0 10)
    (kernel : Measurable k) (range : ∀ z, k z ∈ Icc 0 16.9)
    (average : (∫ z, k z ∂μ.prod ν) ∈ Ico 2.54 2.71)
    (moment : (∫ z, k z ^ 2 ∂μ.prod ν) ≤ 27)
    (first : Launch μ K) (second : Launch ν J)
    (cost : (∫ z, (K z.1 + J z.2) * k z ∂μ.prod ν) ≤ 191)
    (daughter : Measurable H) (birth : ∀ z, H z ∈ Icc 3500 3900) :
    ∃ u v x, Cell μ ν q S k u v K J H x := by
  obtain ⟨u,v,d⟩ := exists_depletion scale duration kernel range average moment
  exact ⟨u,v,d.exists_cell first second cost daughter birth⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
