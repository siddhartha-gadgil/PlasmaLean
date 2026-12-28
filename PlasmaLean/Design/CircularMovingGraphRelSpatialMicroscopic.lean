/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasured
public import PlasmaLean.Design.CircularMovingGraphRelOperationLocal
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteBurn

/-! # The untouched-cell requirement for a completed run -/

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

/-- Microscopic identification on all time slices, allowing a common lower
threshold on the dilation before selecting a pulse. -/
def Microscopic (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e : ℝ) : Prop :=
  ∀ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ →
    P.c = c → P.q = 0.01 → 0 < P.A → 0 < P₀ → 0 < R → 0 ≤ N → P₀ ≤ Q →
    ∀ (pN : 0 ≤ P.A+10*N) (α : Fin 6 → ℝ), (∀ i, 0 ≤ α i) →
    ∀ (L : ℝ), Q < L → ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ᶠ Λ : ℝ in atTop, 0 < Λ →
      ∀ (r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
        (Sensors.radial _ pN F hi) (fun i s => α i/s^3) Λ) (u : ℝ → Space → Cell),
      Every.Traces a.p P masses (charges e) (fun i s => α i/s^3) 10 L (Λ*R+10)
        (P.A+10*N) r.g (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u →
      Operation.Local u x y (Dilation.back Λ ⁻¹' core v.R v.z)
        (Dilation.back Λ ⁻¹' core v.S v.w) 13

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
