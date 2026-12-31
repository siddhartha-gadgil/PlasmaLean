/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalInstall

/-! # Arbitrarily small contact and the optimal electric fit on the same pulse -/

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

/-- Choose a physical installation once, then specify the target gap
j in metres and the tolerated record count per initial electron θ.
At high thermal scattering the *same* ten-second measured pulse has
small path contact and an optimal quartic fit with inverse-rate duration,
simultaneously for the total energy and all indicated polarizations. -/
theorem Installed.joint (f : Installed a R₀) (pj : 0 < j) (pθ : 0 < θ)
    (pt : 0 < t) (e : 0 < η) (u : η < 1) (g : 0 < γ)
    (z : γ < 2 / (1 + η)) (o : 0 < ξ) (h : ξ < η) :
    ∃ N > (0:ℝ), ∃ A > (0:ℝ), ∃ B₀ > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → Floor N α →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3),
      d.profile = a.d₀.profile ∧ ∃ r : Measurement d,
        Recorded r y K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
        Onset.CommonResponse a.d₀ a.m a.c₁ a.c₂ r ∧
        Readings a.d₀ r t η γ ξ A B₀ ∧
        ∃ s Q, Observed r R₀ s Q ∧ ∀ U : Set Space,
          (∀ x ∈ U, ∀ z ∈ launchSet v w Λ, j ≤ dist x z) →
            impact Q U (count x J ε w Λ S) < θ := by
  obtain ⟨N,pN,A,pA,B₀,pB,k⟩ := readings a.d₀ a.polarized pt e u g z o h
  refine ⟨max N (threshold b S w Λ L j θ), pN.trans_le (le_max_left _ _), A, pA, B₀, pB, ?_⟩
  intro α n fl
  obtain ⟨d,de,r,m,c,s,Q,l⟩ := f.2 α n
  have hl : N ≤ α 0 := (max_le_iff.mp (fl 0)).1
  have hv : N ≤ α 0 + α 2 := hl.trans (le_add_of_nonneg_right (n 2))
  exact ⟨d,de,r,m,c,k α n hv d r,s,Q,l,fun _ sep =>
    l.small pj pθ (fun i => (max_le_iff.mp (fl i)).2) sep⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
