/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelease

/-! # Quantitative observations for the entire family of six-species pulses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}

open PulseEvents

/-- Measurements refer to the accepted events of this run at every cut
and time. The mass defect is used only for the literal energy. -/
structure PulsePlan.Readings {tol : ℝ}
    (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (h : PulseHistory 10) : Prop where
  passed : Passed p.labels.cuts r.input.state.signals r.system.meter p.grid (SI.light*Λ)
    (Cuts.electric p.U ε r.input.state.charge) h
  margins : MeasuredMargins (p.labels.cuts.geometry.count
    (occupied (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) p.E)) h
  events : ∀ j ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, (PulseEvents.count h j).rate t =
    ∫ z in p.U j, (10:ℝ)^20 * Operation.events a.p P (Operation.restore r.cells t z)
  fuel : (PulseEvents.ledger passed.ledger).CountBalance
  physical : 16.3396 < (literal h).fusion.total 10 /
    ((h.startupAbsorbed : ℝ)+(h.volume 1).aux.total 10)

def PulsePlan.Quantified (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)
    (H : Space → Space) (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ)
    (s : Sensors) (rate : Fin 6 → ℝ → ℝ) (tol : ℝ := 0) : Prop :=
  ∀ plant : Plant, plant.Safe →
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol), ∀ r,
      o.solves r ∧ o.charge r = r.input.state.charge ∧ o.field r = r.system.E ∧
      p.Readings r (o.history r) ∧
      o.kinetics.Matches (o.history r) ∧ Operation.PlantReadings plant (o.history r)

theorem PulsePlan.Accurate.quantified {tol : ℝ}
    {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ} {ha : a.Sharp}
    (m : p.Accurate ha) (z : p.Serves (v:=v) H ε P P₀ R N Q L s rate tol) :
    p.Quantified (v:=v) H ε P P₀ R N Q L s rate tol := by
  intro plant safe
  obtain ⟨o,q⟩ := z plant safe
  refine ⟨o,fun r => ?_⟩
  obtain ⟨sol,charge,field,pass,rest⟩ := q r
  have d := m.margins r.valid pass
  exact ⟨sol,charge,field,⟨pass,d,fun _ hr _ ht => PulseEvents.measured a pass hr ht,
    PulseEvents.balance pass.ledger,PulseEvents.gain d⟩,rest⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
