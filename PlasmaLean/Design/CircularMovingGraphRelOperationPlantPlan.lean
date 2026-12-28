/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationPlantObserve
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPlan

/-! # Operating observations tied to the specified plant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel Rel.Mild Cuts
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open PlasmaLean.Contract
open scoped NNReal ENNReal

open Pulse
variable {a : Rel.Kernel.Preparation} {c : ℝ}
    {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {I O W B : Set Space} {u v C Λ : ℝ}

/-- Fix the plant for the entire family before selecting the solution.
Each reported history uses its two wall readings and its actual electric draw. -/
theorem PulsePlan.plant (q : PulsePlan x y I O W B u v C Λ)
    {ε : ℝ} {Z : Type} (s : Z → SI.Input (Dilation.back (SI.light*Λ) ⁻¹' W))
    (k : ∀ i, (s i).Valid x y (Dilation.back (SI.light*Λ) ⁻¹' I)
      (Dilation.back (SI.light*Λ) ⁻¹' O) (SI.light*13) C ε)
    (p : Plant) (safe : p.Safe) :
    ∃ o : Observation q.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε Z, ∀ i,
      o.solves i ∧ o.charge i = (s i).state.charge ∧ o.field i = (s i).thermal.E ∧
      Passed q.labels.cuts (s i).state.signals (s i).thermal.meter q.grid (SI.light*Λ)
        (Cuts.electric q.U ε (s i).state.charge) (o.history i) ∧
      o.kinetics.Matches (o.history i) ∧ Operation.PlantReadings p (o.history i) := by
  obtain ⟨o,m⟩ := q.observe s k p safe
  refine ⟨Operation.plantObservation p o,fun i => ?_⟩
  obtain ⟨d,a,f,b,t⟩ := m i
  exact ⟨d,a,f,Operation.plant_history safe b t⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
