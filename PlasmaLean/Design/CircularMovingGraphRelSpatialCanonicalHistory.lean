/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalReadings

/-! # Transporting the observation with all original histories -/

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

variable {D : ℝ}

/-- Given any actual observation of the old representatives, replace the
fields and their kinetic realization simultaneously for all trajectories.
The original observer's cuts, grid, charges and histories are preserved.
The new field probes still converge to the recorded electric diagnostic. -/
theorem CanonicalTransfer.preserve
    (tr : CanonicalTransfer v H x y ε P P₀ R N Q L s rate W C Λ)
    (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi D Λ)
    (o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ))
    (ho : ∀ r, o.solves r ∧ o.charge r = r.input.state.charge ∧ p.Readings r (o.history r)) :
    let X := MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ
    let Y := MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ
    ∃ f : X → Y, ∃ d : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε X,
      d.history = o.history ∧ d.solves = o.solves ∧ d.charge = o.charge ∧
      ∀ r, let z := f r
        z.Canonical ∧ r.Same z ∧ d.solves r ∧ d.charge r = z.input.state.charge ∧
        d.field r = z.system.E ∧ p.Readings r (d.history r) ∧
        Passed p.labels.cuts z.input.state.signals z.system.meter p.grid (SI.light*Λ)
          (Cuts.electric p.U ε z.input.state.charge) (d.history r) ∧
        d.kinetics.Matches (d.history r) := by
  intro X Y
  choose f k using fun r : X => tr r
  have same (r : X) : r.Same (f r) := ⟨(k r).2.1.symm,(k r).2.2.symm⟩
  have ch (r : X) : o.charge r = (f r).input.state.charge :=
    (ho r).2.1.trans (same r).charge
  let d : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε X :=
    { o with
      field := fun r => (f r).system.E
      law := fun r _ => by rw [ch]; exact (f r).valid.gauss }
  refine ⟨f,d,rfl,rfl,rfl,fun r => ?_⟩
  have e := (ho r).2.2
  exact ⟨(k r).1,same r,(ho r).1,ch r,rfl,e,(same r).passed p e.passed,
    d.matches_history p.labels.cuts (subset_closure.trans p.labels.wall) (ho r).1⟩

/-- A single plant observation with the old geometry and histories valid
also for the new canonical representatives. -/
theorem CanonicalTransfer.observe
    (tr : CanonicalTransfer v H x y ε P P₀ R N Q L s rate W C Λ)
    {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi D Λ}
    (q : p.Quantified (v := v) H ε P P₀ R N Q L s rate)
    (plant : Plant) (safe : plant.Safe) :
    let X := MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ
    let Y := MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ
    ∃ f : X → Y, ∃ d : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε X,
      ∀ r, let z := f r
        z.Canonical ∧ r.Same z ∧ d.solves r ∧ d.charge r = z.input.state.charge ∧
        d.field r = z.system.E ∧ p.Readings r (d.history r) ∧
        Passed p.labels.cuts z.input.state.signals z.system.meter p.grid (SI.light*Λ)
          (Cuts.electric p.U ε z.input.state.charge) (d.history r) ∧
        d.kinetics.Matches (d.history r) ∧ Operation.PlantReadings plant (d.history r) := by
  obtain ⟨o,k⟩ := q plant safe
  obtain ⟨f,d,h,_,_,m⟩ := tr.preserve p o (fun r =>
    ⟨(k r).1,(k r).2.1,(k r).2.2.2.1⟩)
  refine ⟨f,d,fun r => ?_⟩
  obtain ⟨j,b,g,c,l,e,a,w⟩ := m r
  refine ⟨j,b,g,c,l,e,a,w,?_⟩
  rw [h]
  exact (k r).2.2.2.2.2

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
