/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteTrace
public import PlasmaLean.Design.CircularMovingGraphCutLedger

/-! # Physical source rates, inventories and particle fluxes at a cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k : ℝ} {D : Set Space} {s : Signals} {v : PulseVolume 10}

/-- Extensive production per volume and time scales as k⁻².
The lab density, stored inventories and flux densities scale as k⁻¹. -/
def signals (k : ℝ) (s : Signals) : Signals where
  fusion := channel k (k⁻¹^2) s.fusion
  alpha := channel k (k⁻¹^2) s.alpha
  radiation := channel k (k⁻¹^2) s.radiation
  work := channel k (k⁻¹^2) s.work
  sink := channel k (k⁻¹^2) s.sink
  lab := channel k k⁻¹ s.lab
  flux := channel k k⁻¹ s.flux
  count i := channel k k⁻¹ (s.count i)
  current i := channel k k⁻¹ (s.current i)

def sumRate {T : ℝ} (u v : PulseRate T) : PulseRate T :=
  ⟨fun t => u.rate t + v.rate t,u.integrable.add v.integrable⟩

theorem paired (k : ℝ) (u v : PulseRate 10) :
    sumRate (clock k u) (clock k v) = clock k (Burn.Operating.pair 1 1 u v) := by
  simp [clock,sumRate,Burn.Operating.pair,mul_add]

/-- Direct readings in SI units and time-integrated normal currents. -/
structure Counts {T : ℝ} (D : Set Space) (s : Signals) (v : PulseVolume T) : Prop where
  alpha : ∀ t ∈ Icc (0:ℝ) T, v.alphaDep.rate t = Cuts.mass D s.alpha t
  rad : ∀ t ∈ Icc (0:ℝ) T, v.radiation.rate t = Cuts.mass D s.radiation t
  fusion : ∀ t ∈ Icc (0:ℝ) T, v.fusion.rate t = Cuts.mass D s.fusion t
  aux : ∀ t ∈ Icc (0:ℝ) T, v.aux.rate t = 0
  fuel : ∀ t ∈ Icc (0:ℝ) T, ∀ i, (v.species i).fueling.rate t = 0
  other : ∀ t ∈ Icc (0:ℝ) T, ∀ i, (v.species i).otherSource.rate t = 0
  count : ∀ t ∈ Icc (0:ℝ) T, ∀ i, (v.species i).inventory t = Cuts.mass D (s.count i) t
  outward : ∀ i, Cuts.Trace D (s.current i)
    (sumRate (v.species i).neoParticles (v.species i).otherParticles)

theorem counts (p : 0 < k) (pk : 1 ≤ k) (m : MeasurableSet D) (b : Meter D s v) :
    Counts (region k D) (signals k s) (account k v) := by
  constructor
  · intro t ht
    simp only [signals,power p m,account,clock,b.alpha _ (clock_time p ht)]
  · intro t ht
    simp only [signals,power p m,account,clock,b.rad _ (clock_time p ht)]
  · intro t ht
    simp only [signals,power p m,account,clock,b.fusion _ (clock_time p ht)]
  · intro t ht
    simp only [account,clock,b.aux _ (clock_time p ht),mul_zero]
  · intro t ht i
    simp only [account,species,clock,b.fuel _ (clock_time p ht),mul_zero]
  · intro t ht i
    simp only [account,species,clock,b.other _ (clock_time p ht),mul_zero]
  · intro t ht i
    simp only [signals,amount p m,account,species,b.count _ (clock_time p ht)]
  intro i
  simp only [account,species,paired]
  exact trace p pk m (b.outward i)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
