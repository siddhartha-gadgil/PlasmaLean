/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelLimit

/-! # Two parameters suffice for the residual field after dipole subtraction -/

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

def responseAt (r : Physical d L hi α K) (a : Spectrum) :=
  term a (chargeUnit ε) L (orbitDrive r a)

/-- Retain only the tritium and fast-helium exposures. -/
theorem response_select (r : Physical d L hi α K) (hL : b.Q ≤ L)
    (g : ∀ i : Fin 6, i = 0 ∨ i = 2 → a.k i = 0 ∧ i ∉ a.lost) :
    responseAt r a = responseAt r (selectRates {1,4} a) := by
  have v (i : Fin 6) (u : i ≠ 3) (w : i ≠ 5) :
      a.k i = (selectRates {1,4} a).k i ∧
      (i ∈ a.lost ↔ i ∈ (selectRates {1,4} a).lost) := by
    by_cases m : i = 1 ∨ i = 4
    · simp [selectRates,keep,m]
    obtain ⟨x,y⟩ := g i (by omega)
    simp [selectRates,keep,x,y]
  have z : orbitDrive r (selectRates {1,4} a) = orbitDrive r a := by
    funext t
    simp [orbitDrive,selectRates,keep]
  rw [responseAt,responseAt,z,term,term]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
  rw [Spectrum.applyTo,Spectrum.applyTo]
  exact setIntegral_congr_fun measurableSet_Ioc fun s i => kernels r hL v a (t-s) i.1.le

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (hL : b.Q ≤ L)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


include hL in
theorem Track.response (h : Track a y α) :
    Tendsto (fun n => responseAt r₀ (Spectrum.atTime (α n) (y n)⁻¹)) atTop
      (𝓝 (responseAt r₀ a)) := by
  obtain ⟨B,_,k⟩ := driver_bounded r₀ hL
  exact h.continuous_term (R:=B)
    (fun _ => driver_cont _ hL _) (fun _ s i => k _ s i.1.le)
    (fun _ i => h.driver_limit r₀ hL i.1)

include hL in
theorem Track.result (h : Track a y α)
    (k : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i/y n) atTop (𝓝 0))
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d L hi (α n) K'),
      ‖((1/y n)^2)⁻¹ • regular r (1/y n) - responseAt r₀ (selectRates {1,4} a)‖ ≤ η := by
  rw [← response_select r₀ hL (fun i z => h.identify (k i z))]
  exact h.maxwell d (h.exposure r₀ hL k) (driver_cont r₀ hL a) hL k p
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
