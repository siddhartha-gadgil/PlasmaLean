/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnMoment

/-! # An end-to-end inequality for a supplied velocity-selected burn path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}




open Bath.Burn

namespace Depletion
variable (d : Depletion μ ν q S k u v) {x : ℝ → State}
include d

theorem count (p : Source x S)
    (r : ∀ t ∈ Icc 0 S, (x t).R = eventRate μ ν q k u v t)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    (∫ z, u t z ∂μ) = 1 - 2 * (x t).b := by
  rcases ht.1.eq_or_lt with a|a
  · subst t
    simp [d.init₁,p.initial.1]
  let f := fun s => (∫ z, u s z ∂μ) + 2 * (x s).b
  have c : ContinuousOn (fun s => ∫ z, u s z ∂μ) (Icc 0 S) := by
    simpa only [one_mul] using d.survivor_continuous (G := fun _ => 1)
      measurable_const (fun z => le_refl ‖(1:ℝ)‖)
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have cf : ContinuousOn f (Icc 0 t) :=
    (c.mono sub).add (continuousOn_const.mul (fun s hs =>
      (p.rates s (sub hs)).burn.continuousAt.continuousWithinAt))
  have df (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f 0 s := by
    have ho : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hd := d.derivative ho (G := fun _ => 1) measurable_const
      (fun z => le_refl ‖(1:ℝ)‖)
    simp only [one_mul] at hd
    convert hd.add ((p.rates s (Ioo_subset_Icc_self ho)).burn.const_mul 2) using 1
    rw [r s (Ioo_subset_Icc_self ho),eventRate]
    ring
  obtain ⟨z,_,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) a cf df
  have m := (eq_div_iff (sub_pos.mpr a).ne').mp h
  simp only [f,d.init₁,integral_const,probReal_univ,one_smul,p.initial.1] at m
  linarith

/-- The input moments are taken in the launch law of this species alone. -/
theorem temperature {K : X → ℝ} (p : Source x S)
    (r : ∀ t ∈ Icc 0 S, (x t).R = eventRate μ ν q k u v t)
    (ik : Integrable K μ) (iv : Integrable (fun z => (K z - 22.5)^2) μ)
    (mean : (∫ z, K z ∂μ) = 22.5) (variance : (∫ z, (K z - 22.5)^2 ∂μ) ≤ 340)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    11.4 < 2/3 * ((∫ z, K z * u t z ∂μ) / (∫ z, u t z ∂μ)) := by
  apply fuel_temperature ik iv mean variance (d.du t ht).1
    (ae_of_all _ (d.fraction ht))
  rw [d.count p r ht]
  linarith [(p.cumulative t ht).1]

omit d in
theorem flip_rate (t : ℝ) :
    eventRate ν μ q (fun z => k z.swap) v u t = eventRate μ ν q k u v t := by
  unfold eventRate
  congr 1
  rw [← integral_prod_swap (fun z : X × Y => k z * u t z.1 * v t z.2)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [Prod.fst_swap, Prod.snd_swap]; ring

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
