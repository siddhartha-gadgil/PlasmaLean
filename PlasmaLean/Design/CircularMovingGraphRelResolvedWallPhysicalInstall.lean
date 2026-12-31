/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalReadout

/-! # A fixed launch with physical observations at every rate -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

open Removal
variable {K C₁ C E₀ B Z R ρ H ζ l joules frac Lₘ Hₘ δ R₀ : ℝ} {X : InterfacePrice}
variable {a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ}
variable {j t η γ ξ θ A B₀ : ℝ}

/-- A fixed installation, with an all-space observation of every
measured continuation. The geometric and launch data precede all six
scattering rates, every target gap and every requested tolerance. -/
def Installed (a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ)
    (R₀ : ℝ) : Prop :=
  0 < count x J ε w Λ S ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3),
      d.profile = a.d₀.profile ∧ ∃ r : Measurement d,
        Recorded r y K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
        Onset.CommonResponse a.d₀ a.m a.c₁ a.c₂ r ∧ ∃ s Q, Observed r R₀ s Q

theorem install (a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ)
    (h : Observations b Λ L R₀ hi) : Installed a R₀ := by
  refine ⟨count_pos a.r₀, ?_⟩
  intro α n
  obtain ⟨d,e,r,k,f,_⟩ := a.all α n
  exact ⟨d,e,r,k,f,h n r⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
