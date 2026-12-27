/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnCell

/-! # Homogeneous charged pressure and absorbed-input gain on the same burn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}




open Bath.Burn


namespace Cell
variable {x : ℝ → State} {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ}
  (c : Cell μ ν q S k u v K J H x)
include c


/-- The measured temperature and pressure moments of both surviving populations,
in units per initial electron, with no inference of electrical generation. -/
theorem performance (duration : 9.75 ≤ S) :
    Pulse x S ∧
    (∀ t ∈ Icc 0 S,
      0.8645 < (∫ z, u t z ∂μ) ∧ 0.8645 < (∫ z, v t z ∂ν) ∧
      11.4 < 2/3 * ((∫ z, K z * u t z ∂μ) / (∫ z, u t z ∂μ)) ∧
      11.4 < 2/3 * ((∫ z, J z * v t z ∂ν) / (∫ z, v t z ∂ν)) ∧
      10.4 < 2*(x t).u/3 ∧
      (2:ℝ)/3 * (fuelEnergy μ K u t + fuelEnergy ν J v t + (x t).WF +
        22.5*(x t).ash + (x t).WE) = 30 ∧
      3 < (x t).C ∧ (x t).C < 27) ∧
    0.04091 < (x S).b ∧
    13.08 < fusion x S / input x S ∧ 2.33 < netDeposit x S / input x S := by
  have p := c.source
  have r (t : ℝ) (ht : t ∈ Icc 0 S) : (x t).R =
      eventRate ν μ q (fun z => k z.swap) v u t := by
    rw [c.reaction t ht,Depletion.flip_rate]
  have b := burn_count p.pulse duration (fun t ht => by
    rw [c.reaction t ht]; exact (c.d.rate ht).1)
  refine ⟨p.pulse,?_,b,p.pulse.gains b⟩
  intro t ht
  have h := p.pulse.bounds t ht
  refine ⟨?_,?_,
    c.d.temperature p c.reaction c.first.integrable c.first.central c.first.mean c.first.variance ht,
    c.d.flip.temperature p r c.second.integrable c.second.central c.second.mean c.second.variance ht,
    h.temp.2.2,?_,h.cooling⟩
  · rw [c.d.count p c.reaction ht]
    linarith [h.burn]
  · rw [c.d.flip.count p r ht]
    linarith [h.burn]
  · rw [c.remaining ht]
    exact (x t).pressure

end Cell

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
