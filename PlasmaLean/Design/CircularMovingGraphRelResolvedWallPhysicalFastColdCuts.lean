/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdStocks
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdRadius

/-! # Momentum radii of the two current-carrying launch species -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

def ElectronRadius (z : Zone a c N) (R : ℝ) : Prop :=
  100 ≤ R ∧ ∀ p : Space, (calibrated z).E.packet.f p ≠ 0 → ‖p‖ ≤ R

theorem radius_fuel (z : Zone a c N) (p : Space) (h : (calibrated z).D.packet.f p ≠ 0) :
    ‖p‖ ≤ 40000 := by
  apply packet_radius _ (by norm_num) (cold_deuterium z) _ _ h
  change (200:ℝ) * (2 * Collision.D + 200) ≤ 40000^2
  norm_num [Collision.D,restEnergy,Bosch.D]

theorem radius_electron (z : Zone a c N) : ElectronRadius z 244 := by
  refine ⟨by norm_num,packet_radius _ (by norm_num) (cold_electron z) ?_⟩
  have m : (calibrated z).E.mass ≤ 511 := Rel.mass_bounds.2.1.le
  linarith

theorem radius_sharp (z : Zone a c N) (j : a.Sharp) : ElectronRadius z 190 := by
  refine ⟨by norm_num,packet_radius _ (by norm_num) (cold_sharp z j) ?_⟩
  have m : (calibrated z).E.mass ≤ 511 := Rel.mass_bounds.2.1.le
  linarith

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
