/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetContinuous

/-! # Retention of selected channels at finite or infinite exposure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


def keep (U : Set (Fin 6)) (f : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i ∈ U then f i else 0

def selectRates (U : Set (Fin 6)) (a : Spectrum) : Spectrum where
  k := keep U a.k
  lost := U ∩ a.lost
  pos i := by unfold keep; split; exact a.pos i; exact le_rfl
  zero i h := by rw [keep,ite_eq_left h.1,a.zero _ h.2]

theorem Track.keep (h : Track a y α) (U : Set (Fin 6)) :
    Track (selectRates U a) y (fun n => Spectral.keep U (α n)) where
  py := h.py
  pos n i := by unfold Spectral.keep; split; exact h.pos n i; exact le_rfl
  high := h.high
  finite i l := by
    by_cases m : i ∈ U
    · have k : i ∉ a.lost := fun v => l ⟨m,v⟩
      simpa [selectRates,Spectral.keep,m] using h.finite i k
    simp [selectRates,Spectral.keep,m]
  diverge i l := by
    simpa [Spectral.keep,l.1] using h.diverge i l.2

theorem idle_keep {β : Fin 6 → ℝ} (r : Physical d L hi β K)
    (k : ∀ i : Fin 6, i < 3 → a.k i = 0 ∧ i ∉ a.lost) :
    term a (chargeUnit ε) L (fun _ => pack (driver r)) =
      term (selectRates {4} a) (chargeUnit ε) L (fun _ => pack (driver r)) := by
  have g (i : Fin 6) (u : i ≠ 3) (v : i ≠ 5) :
      a.k i = (selectRates {4} a).k i ∧ (i ∈ a.lost ↔ i ∈ (selectRates {4} a).lost) := by
    by_cases e : i = 4
    · simp [e,selectRates,keep]
    have j : i < 3 := by omega
    obtain ⟨x,y⟩ := k i j
    simp [selectRates,keep,e,x,y]
  have z (s : ℝ) : a.kernel (chargeUnit ε) L s (pack (driver r)) =
      (selectRates {4} a).kernel (chargeUnit ε) L s (pack (driver r)) := kernel_same r
    (fun i u v => (g i u v).1) (fun i u v => (g i u v).2) s
  simp only [term,Spectrum.applyTo,z]
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
