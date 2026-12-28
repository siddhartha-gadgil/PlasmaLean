/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyBalance
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeter

/-! # All-time energy accounting for a complete run -/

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

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space} {pt : (0:ℝ) ≤ 10}
    {e : ℝ} {u : ℝ → Space → Cell}

/-- An unsmoothed complete pulse with the simultaneous traces satisfies the
energy identities with and without the static winding field on the closed interval. -/
theorem CompleteRun.energy_balance (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (g : Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N) r.g
      (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u)
    (ch : Continuous H) (sg : Sample.Singular L rate) :
    Every.EnergyBalance a.p P u (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J := by
  have h : Continuous (H ∘ Dilation.back Λ) := ch.comp (by unfold Dilation.back; fun_prop)
  obtain ⟨_,q⟩ := (g.box 0 0).exists
  exact Every.energy_balance g r.whole (q.1.trans q.2) h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) r.meas sg r.raw r.total

/-- For the inverse-cube rate law the energy identities hold for precisely the
cells used by the thermal measurement. -/
theorem MeteredRun.energy_balance {α : Fin 6 → ℝ}
    (r : MeteredRun v H x y ε P P₀ R N Q L s (fun i z => α i/z^3) W C Λ tol)
    (ch : Continuous H) (pos : ∀ i, 0 ≤ α i) :
    Every.EnergyBalance a.p P r.cells (r.run.run 0).w (r.run.run 0).u₀
      (H ∘ Dilation.back Λ) r.run.J :=
  r.run.energy_balance r.traces ch (SheetRun.cube_rates pos rfl L).2.2

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
