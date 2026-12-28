/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutThermal
public import PlasmaLean.Design.CircularMovingGraphCutGauss

/-! # A measured history with the prescribed safe plant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open GraphMetric.Cuts
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open PlasmaLean.Contract
open scoped NNReal ENNReal

/-- Plant measurements are recorded for the specified plant, uniformly
over all solutions projected by the same observation. -/
structure PlantReadings (p : Plant) (h : PulseHistory 10) : Prop where
  temp : h.wallTemperature = p.temp
  flux : h.wallHeatFlux = p.flux
  drawn : h.drawnCycleElectric = p.drawn
  gross : h.grossCycleElectric = 0

/-- The plant specifies the two wall histories and electric draw. The
absorbed-gain experiment gives no gross electric output. All spatial and
kinetic readings, including absorbed startup energy, are retained. -/
def recordPlant (p : Plant) (h : PulseHistory 10) : PulseHistory 10 :=
  { h with
    wallTemperature := p.temp
    wallHeatFlux := p.flux
    drawnCycleElectric := p.drawn
    grossCycleElectric := 0 }

theorem plant_readings (p : Plant) (h : PulseHistory 10) :
    PlantReadings p (recordPlant p h) := ⟨rfl,rfl,rfl,rfl⟩

theorem plant_unchanged (p : Plant) (h : PulseHistory 10) :
    (recordPlant p h).volume = h.volume ∧
    (recordPlant p h).radialElectricField = h.radialElectricField ∧
    (recordPlant p h).startupAbsorbed = h.startupAbsorbed := ⟨rfl,rfl,rfl⟩

variable {p : Plant} {h : PulseHistory 10} {g : Geometry} {ρ : ℝ}

/-- Both exact prefix balances depend only on the fixed spatial readings. -/
theorem plant_ledger (safe : p.Safe) (d : Retain.SpatialLedger g ρ h) :
    Retain.SpatialLedger g ρ (recordPlant p h) :=
  ⟨⟨d.heat,d.particles⟩,d.alpha,d.radiation,d.fusion,d.auxiliary,d.fueling,d.other,
    d.sealed,d.initial,d.startup,p,safe,rfl,rfl,rfl,rfl⟩

/-- The goal is absorbed gain. Its energy denominator is unchanged.
The selected plant must independently satisfy the wall tests. -/
theorem plant_performance (safe : p.Safe) (d : FinitePulsePerformance (Retain.spatialTarget g) h) :
    FinitePulsePerformance (Retain.spatialTarget g) (recordPlant p h) := by
  obtain ⟨⟨tr,op⟩,e⟩ := d
  refine ⟨⟨?_,?_⟩,e⟩
  · obtain ⟨e,n,f,r⟩ := tr
    exact ⟨e,n,f,r⟩
  exact ⟨op.core,op.edge,op.aux,op.fueling,safe,op.localInputs,op.alphaAvailable⟩

theorem plant_passed {A O E B : Set Space} {U : ℝ → Set Space} {n : Nested A O E B U}
    {s : Signals} {f : Thermal} {k : Finset (Fin 3 → ℤ)} {L : ℝ} {e : ℝ → ℝ → ℝ}
    (safe : p.Safe) (a : Passed n s f k L e h) :
    Passed n s f k L e (recordPlant p h) := by
  have r := a.recorded
  have m := a.profile
  exact ⟨⟨r.meter,r.heat,r.particles,r.fusion,r.dep⟩,a.electric_eq,⟨m.density,m.temperature⟩,
    plant_ledger safe a.ledger,a.energy,plant_performance safe a.performance⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
