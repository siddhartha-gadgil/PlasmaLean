/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCounts

/-! # Physical energy flux, work and the integrated thermal ledger -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k : ℝ} {D : Set Space} {s : Signals} {v : PulseVolume 10}

/-- Outward energy is read by physical flux probes. Work and sink
are volume integrals. The change in the bulk correction is retained. -/
def HeatAccount {T : ℝ} (D : Set Space) (s : Signals) (v : PulseVolume T) : Prop :=
  ∃ flux work sink drift : PulseRate T, ∃ bulk : ℝ → ℝ,
    Cuts.Trace D s.flux flux ∧
    (∀ t ∈ Icc (0:ℝ) T, v.energy t = Cuts.mass D s.lab t - bulk t) ∧
    (∀ t ∈ Icc (0:ℝ) T, bulk t - bulk 0 = drift.total t) ∧
    (∀ t ∈ Icc (0:ℝ) T, work.rate t = Cuts.mass D s.work t) ∧
    (∀ t ∈ Icc (0:ℝ) T, sink.rate t = Cuts.mass D s.sink t) ∧
    (∀ t ∈ Icc (0:ℝ) T, v.otherLoss.total t + v.neoEnergy t +
        PulseSpecies.sum (fun i => (v.species i).turbulentHeat.total t) =
      sink.total t + flux.total t - work.total t + drift.total t)

theorem energy (p : 0 < k) (pk : 1 ≤ k) (m : MeasurableSet D) (b : Meter D s v) :
    HeatAccount (region k D) (signals k s) (account k v) := by
  obtain ⟨f,w,r,z,e,a,h,y,g,n,j⟩ := b.thermal
  refine ⟨clock k f,clock k w,clock k r,clock k z,fun t => k^2*e (t/k),
    trace p pk m a,?_,?_,?_,?_,?_⟩
  · intro t ht
    simp only [stored,signals,amount p m,h _ (clock_time p ht),mul_sub]
  · intro t ht
    dsimp only
    rw [zero_div,clock_total p,← mul_sub,y _ (clock_time p ht)]
  · intro t ht
    simp only [signals,power p m,clock,g _ (clock_time p ht)]
  · intro t ht
    simp only [signals,power p m,clock,n _ (clock_time p ht)]
  intro t ht
  have u := congrArg (fun x : ℝ => k^2*x) (j _ (clock_time p ht))
  rw [neo p]
  simpa only [account,species,clock_total p,PulseSpecies.sum,mul_add,mul_sub] using u

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
