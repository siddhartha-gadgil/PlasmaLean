/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnEvolution

/-! # Depletion identities for bounded observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}



namespace Depletion
variable (d : Depletion μ ν q S k u v)
  {K : X → ℝ} {J : Y → ℝ} {t : ℝ}
include d

theorem fuel_deriv (mK : Measurable K) (mJ : Measurable J) (bK : ∀ x, ‖K x‖ ≤ 200) (bJ : ∀ x, ‖J x‖ ≤ 200) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => fuelEnergy μ K u s + fuelEnergy ν J v s)
      (-spent μ ν q k u v (fun z => K z.1 + J z.2) t) t := by
  have A := d.derivative ht mK bK
  have B := d.flip.derivative ht mJ bJ
  rw [← integral_prod_swap (fun z : Y × X =>
    J z.1 * (k z.swap * v t z.1 * u t z.2))] at B
  simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap] at B
  have ct : t ∈ Icc 0 S := Ioo_subset_Icc_self ht
  have i : Integrable (fun z => K z.1 * (k z * u t z.1 * v t z.2)) (μ.prod ν) :=
    Integrable.of_bound (d.pair_meas ct mK).aestronglyMeasurable _
      (ae_of_all _ (d.pair_norm ct bK))
  have j : Integrable (fun z => J z.2 * (k z * v t z.2 * u t z.1)) (μ.prod ν) := by
    refine Integrable.of_bound ((d.flip.pair_meas ct mJ).comp
      measurable_swap).aestronglyMeasurable (200*16.9) ?_
    exact ae_of_all _ fun z => d.flip.pair_norm ct bJ z.swap
  convert (A.div_const 2).add (B.div_const 2) using 1
  · rfl
  unfold spent
  rw [show (fun z : X × Y => (K z.1 + J z.2) * (k z * u t z.1 * v t z.2)) =
    (fun z => K z.1 * (k z * u t z.1 * v t z.2) +
      J z.2 * (k z * v t z.2 * u t z.1)) by ext; ring,integral_add i j]
  ring

theorem fuel_prefix (mK : Measurable K) (mJ : Measurable J)
    (bK : ∀ x, ‖K x‖ ≤ 200) (bJ : ∀ x, ‖J x‖ ≤ 200) (ht : t ∈ Icc 0 S) :
    fuelEnergy μ K u t + fuelEnergy ν J v t =
      fuelEnergy μ K u 0 + fuelEnergy ν J v 0 -
        ∫ s in (0:ℝ)..t, spent μ ν q k u v (fun z => K z.1 + J z.2) s := by
  have c : ContinuousOn (fun s => fuelEnergy μ K u s + fuelEnergy ν J v s) (Icc 0 S) :=
    ((d.survivor_continuous mK bK).div_const _).add
      ((d.flip.survivor_continuous mJ bJ).div_const _)
  have w := d.continuous_spent ((mK.comp measurable_fst).add (mJ.comp measurable_snd))
    (B := 200+200) (fun z => (norm_add_le _ _).trans (add_le_add (bK z.1) (bJ z.2)))
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (c.mono sub)
    (fun _ h => d.fuel_deriv mK mJ bK bJ ⟨h.1,h.2.trans_le ht.2⟩)
    ((w.mono sub).neg.intervalIntegrable_of_Icc ht.1)
  simp only [intervalIntegral.integral_neg] at e
  linarith

end Depletion
end PlasmaLean.Circular.Construction.Flow.Persist.Burn
