/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalGlobal

/-! # One phase chamber and all-space readings for arbitrary angular strengths -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- The aperture and size threshold precede the choice of all six
scattering coefficients. This step uses the global field estimate,
without any geometric separation assumption on a wall or target. -/
theorem uniform (b : Family J x (Spatial.chargeUnit ε) M 10)
    (ql : b.Q < L) (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ R > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
      ∀ {w : ℝ} {W S} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
        (r : Measurement d), ∃ s : SI.System univ, Global r s ∧ ∀ i, (s.u i).R = R := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  have budget := common_all Pulse.Retarded.Tilt.supplies bd (by norm_num : (0:ℝ) < 10)
    pq hq b.box (Spatial.chargeUnit ε) b.R
  obtain ⟨_,_,cost⟩ := budget
  obtain ⟨_,p,prior⟩ := cost L ql F hi
  obtain ⟨_,_,k⟩ := prior.observed bd p
  obtain ⟨_,R,_,_,pd,j⟩ := Spatial.profiles v.a.p b.P L b.box
  refine ⟨R,pd,?_⟩
  filter_upwards [k] with Λ g α n w W S d
  intro r
  obtain ⟨_,_,sd⟩ := SheetRun.cube_rates n rfl R
  obtain ⟨f⟩ := j r.traces
  obtain ⟨o,h⟩ := g n d.evolution univ
  exact global_system r o h f pd sd

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
