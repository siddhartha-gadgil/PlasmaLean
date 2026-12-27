/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnCombined

/-! # Charged energy and temperatures on one reacting trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}




open Bath.Burn


/-- A measured launch energy variable with bounded support, in keV. -/
structure Launch (μ : Measure X) (K : X → ℝ) : Prop where
  measurable : Measurable K
  window : ∀ z, K z ∈ Icc 0 200
  mean : (∫ z, K z ∂μ) = 22.5
  variance : (∫ z, (K z - 22.5)^2 ∂μ) ≤ 340

omit [IsProbabilityMeasure μ] in
theorem Launch.bound {K : X → ℝ} (h : Launch μ K) (z : X) : ‖K z‖ ≤ 200 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (h.window z).1]
  exact (h.window z).2

theorem Launch.integrable {K : X → ℝ} (h : Launch μ K) : Integrable K μ :=
  Integrable.of_bound h.measurable.aestronglyMeasurable 200 (ae_of_all _ h.bound)

theorem Launch.central {K : X → ℝ} (h : Launch μ K) :
    Integrable (fun z => (K z - 22.5)^2) μ := by
  refine Integrable.of_bound
    (((h.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable) 40000 ?_
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [(h.window z).1,(h.window z).2]

def fuelEnergy (μ : Measure X) (K : X → ℝ) (u : ℝ → X → ℝ) (t : ℝ) :=
  (∫ z, K z * u t z ∂μ) / 2

def spent (μ : Measure X) (ν : Measure Y) (q : ℝ) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (I : X × Y → ℝ) (t : ℝ) :=
  q/4 * ∫ z, I z * (k z * u t z.1 * v t z.2) ∂μ.prod ν

namespace Depletion
variable (d : Depletion μ ν q S k u v) {x : ℝ → State}
  {K : X → ℝ} {J : Y → ℝ} {t : ℝ}
include d

theorem energy_in (a : Launch μ K) (b : Launch ν J) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => fuelEnergy μ K u s + fuelEnergy ν J v s)
      (-spent μ ν q k u v (fun z => K z.1 + J z.2) t) t := by
  have A := d.derivative ht a.measurable a.bound
  have B := d.flip.derivative ht b.measurable b.bound
  rw [← integral_prod_swap (fun z : Y × X =>
    J z.1 * (k z.swap * v t z.1 * u t z.2))] at B
  simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap] at B
  have ct : t ∈ Icc 0 S := Ioo_subset_Icc_self ht
  have i : Integrable (fun z => K z.1 * (k z * u t z.1 * v t z.2)) (μ.prod ν) :=
    Integrable.of_bound (d.pair_meas ct a.measurable).aestronglyMeasurable _
      (ae_of_all _ (d.pair_norm ct a.bound))
  have j : Integrable (fun z => J z.2 * (k z * v t z.2 * u t z.1)) (μ.prod ν) := by
    refine Integrable.of_bound ((d.flip.pair_meas ct b.measurable).comp
      measurable_swap).aestronglyMeasurable (200*16.9) ?_
    exact ae_of_all _ fun z => d.flip.pair_norm ct b.bound z.swap
  convert (A.div_const 2).add (B.div_const 2) using 1
  · rfl
  unfold spent
  rw [show (fun z : X × Y => (K z.1 + J z.2) * (k z * u t z.1 * v t z.2)) =
    (fun z => K z.1 * (k z * u t z.1 * v t z.2) +
      J z.2 * (k z * v t z.2 * u t z.1)) by ext; ring,integral_add i j]
  ring

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
