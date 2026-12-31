/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelSource

/-! # Separating tritium from the two launch dipoles -/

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

def others := Spectral.keep {i | i ≠ 1}

theorem fuel_split (α : Fin 6 → ℝ) (i : Fin 6) (g : ℝ → ℝ) (t : ℝ) :
    g (α i*t) - g (primary 1 i*(α 1*t)) = g (others α i*t) - g 0 := by
  by_cases k : i = 1 <;> simp [k,others,Spectral.keep,primary]

variable (d₀ : Loaded b W S w Λ)

theorem remove (α : Fin 6 → ℝ) (t : ℝ) :
    moving d₀ α t - orbit d₀ (α 1*t) =
    moving d₀ (others α) t - launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) := by
  let U := angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun _ r => 1/r^3)
  funext z
  have a := fuel_split α z.2.1 (fun s => U s z) t
  dsimp only [U] at a
  rw [Angular.angular_zero] at a
  rw [Pi.sub_apply,Pi.sub_apply]
  unfold moving Mixed.clock orbit
  rw [angular_rescale x _ _ α,angular_rescale x _ _ (others α),angular_rescale x _ _ (primary 1)]
  exact a

theorem remove_transport (α : Fin 6 → ℝ) (t : ℝ) :
    transport d₀ (moving d₀ α t) - transport d₀ (orbit d₀ (α 1*t)) =
      transport d₀ (moving d₀ (others α) t) -
      transport d₀ (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) := by
  let U := angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun _ r => 1/r^3)
  funext z
  have a := fuel_split α z.2.1 (fun s => transport d₀ (U s) z) t
  dsimp only [U] at a
  rw [Angular.angular_zero] at a
  rw [Pi.sub_apply,Pi.sub_apply]
  unfold transport moving Mixed.clock orbit
  rw [advect_rescale x _ _ α,advect_rescale x _ _ (others α),advect_rescale x _ _ (primary 1)]
  exact a

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


theorem Track.freeze (h : Track a y α)
    (r : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i / y n) atTop (𝓝 0))
    (T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t > (0:ℝ), y n*t ≤ T →
      Angular.Bound (moving d₀ (α n) t - orbit d₀ (α n 1*t)) η ∧
      Angular.Bound (transport d₀ (moving d₀ (α n) t) -
        transport d₀ (orbit d₀ (α n 1*t))) η := by
  have g (i : Fin 6) (k : i < 3) : Tendsto (fun n => others (α n) i / y n) atTop (𝓝 0) := by
    by_cases j : i = 1
    · simp [j,others,Spectral.keep]
    simpa [others,Spectral.keep,j] using r i (by omega)
  filter_upwards [(h.keep {i | i ≠ 1}).static d₀ g T p] with n w t u l
  rw [remove,remove_transport]
  exact w t u l
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
