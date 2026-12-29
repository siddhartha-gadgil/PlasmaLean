/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreInventory

/-! # Heat budget on a single controlled physical sample -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

variable {τ b c a ρ H h δ e Bmax η minD Z F : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}


/-- Same actuator record as in the measured kinetic and electromagnetic
pulse. This heat budget counts emission at the source. -/
theorem Whole.inventory (q : Whole w ρ H h δ e Bmax η minD Z F) : Store.Inventory a w.run :=
  Store.inventory q.exterior.protected_pulse.scale q.exterior.protected_pulse.positive
    w.record.inventory

open Distributed
open Bath.Burn.Rel.Einstein Grey Device

theorem Whole.capacity (q : Whole w ρ H h δ e Bmax η minD Z F) (Δ : ℝ) (p : 0 < Δ) :
    let k := a^2
    let D := region k (wallSourceRegion d.v w.Λ)
    let M := provision w.P Δ / k
    (∫ z, Distributed.capacity D M z) ≤ volume.real (DiluteMaxwell.vessel a w.Λ d.W) * M := by
  intro k D M
  refine (q.inventory Δ p).2.1.trans_eq ?_
  rw [LaunchSI.vessel_eq]
  have u := q.exterior.protected_pulse
  have t := LaunchSI.size_pos u.scale u.positive
  have i : volume.real (Dilation.back (LaunchSI.size a w.Λ) ⁻¹' d.W) =
      (LaunchSI.size a w.Λ)^3 * volume.real d.W := Dilute.size t d.wall.wall.op.measurableSet
  rw [i]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
