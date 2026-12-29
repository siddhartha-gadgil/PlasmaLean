/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice

/-! # Unchanged time representatives and phase, field and cell estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
namespace CompleteRun


namespace Restoration
open Stability

variable {F Λ tol B : ℝ} {d : 0 ≤ P.A+10*N} {hi : Collision.A+7000 ≤ F}
    {s : Sensors} {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {u : ℝ → Space → Cell} (z : Restoration r d hi) (fl : L ≤ F) (tr : Traced r u)

theorem traces : Traced (z.complete fl tr) u := by
  change Every.Traces _ _ _ _ _ _ _ _ _ r.g (z.runs 0).w (z.runs 0).u₀ _ r.J u
  rw [z.launch,z.field]
  exact tr

theorem resolved {Y : Pulse.Exterior.Profile} {V : ℝ → Cell} {D : Set Space}
    (h : Resolved (z.complete fl tr) u Y V D B) : Resolved r u Y V D B := by
  refine ⟨?_,h.phase,h.cells⟩
  intro t ht
  have a := h.field t ht
  unfold Stability.field
  rw [← z.field]
  exact a

theorem both (h : Both (z.complete fl tr) u B) : Both r u B :=
  ⟨z.resolved fl tr h.1,z.resolved fl tr h.2⟩

end Restoration

end CompleteRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
