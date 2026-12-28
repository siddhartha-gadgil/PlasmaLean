/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationPlant

/-! # Retaining the same plant throughout a kinetic observation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open GraphMetric.Cuts
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open PlasmaLean.Contract
open scoped NNReal ENNReal

variable {U : ℝ → Set Space} {W : Set Space} {ε : ℝ} {Z : Type*}

/-- Only the plant fields of each history are replaced. The family of
solutions, field, charge and all flux probes are identical. -/
def plantObservation (p : Plant) (o : Observation U W 10 ε Z) : Observation U W 10 ε Z where
  solves := o.solves
  history := fun i => recordPlant p (o.history i)
  charge := o.charge
  field := o.field
  law := o.law
  readout := o.readout

theorem plant_observation_eq (p : Plant) (o : Observation U W 10 ε Z) :
    (plantObservation p o).solves = o.solves ∧
    (plantObservation p o).charge = o.charge ∧
    (plantObservation p o).field = o.field ∧
    ∀ i, ((plantObservation p o).history i).volume = (o.history i).volume ∧
      ((plantObservation p o).history i).radialElectricField = (o.history i).radialElectricField ∧
      ((plantObservation p o).history i).startupAbsorbed = (o.history i).startupAbsorbed :=
  ⟨rfl,rfl,rfl,fun i => plant_unchanged p (o.history i)⟩

/-- Matching includes equality of the whole history. For every witness the
same plant is used on both sides, including in each species flux test. -/
theorem plant_matches {o : Observation U W 10 ε Z} {h : PulseHistory 10}
    (p : Plant) (m : o.kinetics.Matches h) :
    (plantObservation p o).kinetics.Matches (recordPlant p h) := by
  intro r hr t ht
  obtain ⟨⟨i,s,e,a⟩,f⟩ := m r hr t ht
  refine ⟨⟨i,s,congrArg (recordPlant p) e,a⟩,?_⟩
  intro j
  obtain ⟨k,sk,ek,ak,jk⟩ := f j
  exact ⟨k,sk,congrArg (recordPlant p) ek,ak,jk⟩

theorem plant_history {A O E B : Set Space} {n : Nested A O E B U}
    {s : Signals} {f : Thermal} {k : Finset (Fin 3 → ℤ)} {L : ℝ} {e : ℝ → ℝ → ℝ}
    {o : Observation U W 10 ε Z} {p : Plant} {i : Z} (safe : p.Safe)
    (a : Passed n s f k L e (o.history i)) (m : o.kinetics.Matches (o.history i)) :
    let g := plantObservation p o
    Passed n s f k L e (g.history i) ∧ g.kinetics.Matches (g.history i) ∧
      PlantReadings p (g.history i) :=
  ⟨plant_passed safe a,plant_matches p m,plant_readings p _⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
