/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnCost

/-! # The total charged pressure and both gain margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}




open Bath.Burn


/-- The microscopic moment assumptions and differential equations for a
homogeneous cell. All three event observables use the same surviving fuel. -/
structure Cell (μ : Measure X) (ν : Measure Y) (q S : ℝ) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (K : X → ℝ) (J : Y → ℝ)
    (H : X × Y → ℝ) (x : ℝ → State) : Prop where
  d : Depletion μ ν q S k u v
  first : Launch μ K
  second : Launch ν J
  meanCharge : (∫ z, (K z.1 + J z.2) * k z ∂μ.prod ν) ≤ 191
  daughter : Measurable H
  birth : ∀ z, H z ∈ Icc 3500 3900
  scale : ∀ t ∈ Icc 0 S, (x t).N = 100*q
  reaction : ∀ t ∈ Icc 0 S, (x t).R = eventRate μ ν q k u v t
  energy : ∀ t ∈ Icc 0 S, (x t).L = spent μ ν q k u v (fun z => K z.1 + J z.2) t
  alpha : ∀ t ∈ Icc 0 S, (x t).Y = spent μ ν q k u v H t
  initial : (x 0).b = 0 ∧ (x 0).fast = 0 ∧ (x 0).lost = 0
  empty : (x 0).ash = 0 ∧ (x 0).WF = 0
  rates : ∀ t ∈ Icc 0 S, Rates x t
  burn : IntervalIntegrable (fun t => (x t).R) volume 0 S
  charge : IntervalIntegrable (fun t => (x t).L) volume 0 S

namespace Cell
variable {x : ℝ → State} {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ}
  (c : Cell μ ν q S k u v K J H x)
include c

theorem source : Source x S := by
  refine ⟨c.d.duration,c.initial,c.empty,c.rates,?_,?_,?_,?_,c.burn,c.charge⟩
  · intro t ht
    rw [c.reaction t ht]
    exact ⟨(rate_floor (ht.2.trans c.d.duration.2)).trans_le (c.d.rate ht).1,(c.d.rate ht).2⟩
  · intro t ht
    rw [c.reaction t ht,c.alpha t ht]
    exact c.d.alpha_power c.daughter c.birth ht
  · intro t ht
    rw [c.energy t ht]
    exact c.d.fuel_cost c.first c.second c.meanCharge ht
  · intro t ht
    rw [c.scale t ht]
    constructor <;> linarith [c.d.scale.1,c.d.scale.2]

theorem remaining {t : ℝ} (ht : t ∈ Icc 0 S) :
    fuelEnergy μ K u t + fuelEnergy ν J v t = 22.5 - (x t).lost := by
  let f := fun s => fuelEnergy μ K u s + fuelEnergy ν J v s + (x s).lost
  have init : f 0 = 22.5 := by
    simp only [f,fuelEnergy,c.d.init₁,c.d.init₂,mul_one,c.first.mean,c.second.mean,c.initial.2.2]
    norm_num
  suffices f t = f 0 by
    rw [init] at this
    unfold f at this
    linarith only [this]
  rcases ht.1.eq_or_lt with a|a
  · subst t
    rfl
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have cf : ContinuousOn f (Icc 0 t) := by
    apply ContinuousOn.add
    · exact (((c.d.survivor_continuous c.first.measurable c.first.bound).div_const 2).add
        ((c.d.flip.survivor_continuous c.second.measurable c.second.bound).div_const 2)).mono sub
    · exact fun s hs => (c.rates s (sub hs)).fuel.continuousAt.continuousWithinAt
  have df (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f 0 s := by
    have ho : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hb := (c.rates s (Ioo_subset_Icc_self ho)).fuel
    rw [c.energy s (Ioo_subset_Icc_self ho)] at hb
    simpa only [neg_add_cancel] using! (c.d.energy_in c.first c.second ho).add hb
  obtain ⟨z,_,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) a cf df
  have m := (eq_div_iff (sub_pos.mpr a).ne').mp h
  linarith only [m]

end Cell

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
