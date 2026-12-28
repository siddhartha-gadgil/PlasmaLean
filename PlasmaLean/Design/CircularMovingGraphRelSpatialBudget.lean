/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialFlow

/-! # One radial field and all signed transport budgets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract






variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}


variable {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Every positive label uses the radial field measured by the same observer
and the sharp-cut fluxes of the same trajectory. -/
def PulsePlan.Budgets
    (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)) : Prop :=
  ∀ u ∈ Ioc (0:ℝ) 1,
    (∀ t ∈ Retain.I, ∀ a, o.Normal r u t a ↔ a = (o.history r).radialElectricField u t) ∧
    (∀ i, ParticleFlow p.labels.cuts.geometry (p.U u) r.input.state.signals (o.history r) u i) ∧
    ThermalFlow p.labels.cuts.geometry (p.U u) r.input.state.signals ((o.history r).volume u) u

theorem PulsePlan.Readings.budgets
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)}
    (m : p.Readings r (o.history r)) (sol : o.solves r)
    (charge : o.charge r = r.input.state.charge) : p.Budgets r o := by
  intro u hu
  refine ⟨?_,m.passed.particle_flow hu,m.passed.thermal_flow hu⟩
  intro t ht a
  rw [o.normal_iff p.labels.cuts (subset_closure.trans p.labels.wall) sol hu ht,
    charge,m.passed.electric_eq]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
