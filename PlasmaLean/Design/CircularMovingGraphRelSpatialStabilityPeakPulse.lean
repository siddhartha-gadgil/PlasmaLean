/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMomentum
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTrace

/-! # Integrated electric work for regularizations of one completed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}


namespace Peak

open Rel.Transfer.Sensors (shift)
open Pulse.Every PathCap
variable {X C C₀ : ℝ}

def physical (e P₀ Q X : ℝ) := max P₀ Q + ‖charges e‖ * X

variable {w : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

/-- The same subluminal speed and the same work budget must cover every
curve. Only the tail of the extraction entering the actual pulse matters. -/
def Works (w : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol) (X : ℝ) :=
  ∃ α : ℝ≥0, α < 1 ∧ Slow masses (physical e P₀ Q X + 1) α ∧
    ∀ᶠ n in atTop, PathCap.Budget α (Species.E (w.k (w.z n)) p (w.run (w.z n)).u) T X

def Late (w : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol) (C : ℝ) :=
  ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂Species.ν,
    C < ‖z.2.2‖ → (w.run (w.z n)).f t z = 0

theorem Works.late (proof : Works w X) : Late w (physical e P₀ Q X) := by
  obtain ⟨α,_,c,g⟩ := proof
  filter_upwards [g] with n b t ht
  let j := w.run (w.z n)
  let src : Mild.Source (charges e) T (P.loss+shift P) P.A N (max P₀ Q)
      (combined P (s.theta a.p) (s.gain a.p P)) :=
    { j.source with reach := fun t ht R p =>
        j.source.reach t ht R ((le_max_right _ _).trans p) }
  have h := b.momentum masses_pos c (Species.B (w.k (w.z n)) p j.D j.u)
    src w.meas (w.pos (w.z n)) (enlarge_start j.prepared.1 (le_max_left P₀ Q)).momentum
    j.full.evolution.equation ht
  filter_upwards [h] with z hz h'
  exact hz (fun m => h'.not_ge (mem_closedBall_zero_iff.mp m))

end Peak
end Stability
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
