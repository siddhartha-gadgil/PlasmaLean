/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPlan
public import PlasmaLean.Design.CircularMovingGraphRelOperationCertified
public import PlasmaLean.Design.CircularMovingGraphRelOperationPlantPlan

/-! # Measurements on the entire family of actual physical solutions -/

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

/-- The completed trajectory, its simultaneous time representative and the
measured thermal system all describe the same pulse. -/
structure MeteredRun (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W : Set Space) (C Λ : ℝ) (tol : ℝ := 0) where
  run : CompleteRun v H x y (Spatial.chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s rate Λ tol
  cells : ℝ → Space → Cell
  traces : Every.Traces a.p P masses (charges (Spatial.chargeUnit ε)) rate 10 L (Λ*R+10)
    (P.A+10*N) run.g (run.run 0).w (run.run 0).u₀ (H ∘ Dilation.back Λ) run.J cells
  clear : Operation.Local cells x y (Dilation.back Λ ⁻¹' core v.R v.z)
    (Dilation.back Λ ⁻¹' core v.S v.w) 13
  system : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)
  certified : run.Certified W cells system
  valid : (Operation.input system a.p P cells).Valid x y
    (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z)
    (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w) (SI.light*13) C ε

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}

def MeteredRun.input {tol : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :=
  Operation.input r.system a.p P r.cells

/-- A single observation on the full family of certified kinetic trajectories.
In particular the measurement is independent of any selected witness. -/
def PulsePlan.Serves (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ)
    (H : Space → Space) (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ)
    (s : Sensors) (rate : Fin 6 → ℝ → ℝ) (tol : ℝ := 0) : Prop :=
  ∀ plant : Plant, plant.Safe →
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' W) 10 ε
      (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol), ∀ r,
      o.solves r ∧ o.charge r = r.input.state.charge ∧ o.field r = r.system.E ∧
      Passed p.labels.cuts r.input.state.signals r.system.meter p.grid (SI.light*Λ)
        (Cuts.electric p.U ε r.input.state.charge) (o.history r) ∧
      o.kinetics.Matches (o.history r) ∧ Operation.PlantReadings plant (o.history r)

theorem PulsePlan.serves_amplitude (tol : ℝ) (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ) :
    p.Serves (v := v) H ε P P₀ R N Q L s rate tol :=
  p.plant (ε := ε) (fun r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol => r.input)
    (fun r => r.valid)

theorem PulsePlan.serves (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ) :
    p.Serves (v := v) H ε P P₀ R N Q L s rate :=
  p.serves_amplitude 0

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
