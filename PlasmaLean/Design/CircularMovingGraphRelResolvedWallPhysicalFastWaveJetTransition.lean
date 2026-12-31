/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelPair

/-! # A two-exposure law at fixed launch on the active-rate scale -/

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

open Onset.Exposure Spectral

def pairSpectrum (u w : ℝ) := Spectrum.finite
  (fun i => if i = 1 then u else if i = 4 then w else 0)

/-- Strong correction after removing the exact deuterium and electron
angular profile. Its two arguments are the tritium and fast-helium
exposures, respectively. -/
def transition (r : Physical d L hi α K) (u w : ℝ) :=
  responseAt r (pairSpectrum u w)

theorem at_pair (r : Physical d L hi a K₀) (α : Fin 6 → ℝ) (s : ℝ) :
    transition r (α 1*s) (α 4*s) =
      responseAt r (Spectrum.atTime (Spectral.keep {1,4} α) s) := by
  unfold transition pairSpectrum Spectrum.atTime
  congr 2
  funext i
  by_cases x : i = 1
  · simp [x,Spectral.keep]
  by_cases y : i = 4 <;> simp [x,y,Spectral.keep]

/-- Scale separation is imposed only for the two species carrying the
release current. All six rates may diverge, with arbitrary ratios. -/
theorem transition_law (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), (1+α 0+α 2)*t ≤ c →
      ‖(t^2)⁻¹ • regular r t - transition r₀ (α 1*t) (α 4*t)‖ ≤ η := by
  refine Spectral.transfer d L hi (fun α t => transition r₀ (α 1*t) (α 4*t))
    {i | i = 0 ∨ i = 2} (fun α => 1+α 0+α 2) ?_ ?_ ?_ p
  · exact fun f => (le_add_of_nonneg_right (f 0)).trans (le_add_of_nonneg_right (f 2))
  · rintro α g i (rfl|rfl)
    · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (g 2))
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (g 0))
  intro a y α l v
  refine ⟨responseAt r₀ (selectRates {1,4} a),?_,fun _ q => l.result r₀ h v q⟩
  exact ((l.keep {1,4}).response r₀ h).congr'
    (Eventually.of_forall fun n => (at_pair r₀ (α n) _).symm)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
