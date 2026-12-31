/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveMeasured

/-! # The uniform free-wave limit on actual fixed devices -/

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


/-- The angular rates tend jointly to infinity after the device has
been fixed. The Maxwell field has no initial delay. The L² comparison
in SI units removes just the prescribed stationary coil field. -/
theorem fixed_wave (b : Family J x (Spatial.chargeUnit ε) M 10) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
      Chamber d L hi ∧ ∃ Y, Isotropic d L hi Y ∧
      ∀ η > (0:ℝ), ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
        (∫ t in (0:ℝ)..10, ‖r.evolution.J t‖) ≤ η ∧
        ∀ t ∈ Icc (0:ℝ) 10, Approx r t η := by
  obtain ⟨L₀,l,g⟩ := fixed_relaxation b pw
  refine ⟨L₀,l,?_⟩
  intro L q F f hi Λ W S d
  obtain ⟨h,Y,y,_⟩ := g L q F f hi d
  refine ⟨h,Y,y,?_⟩
  intro η p
  filter_upwards [current_small h p,measured h p] with α j k K r
  exact ⟨j r,k r⟩

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
