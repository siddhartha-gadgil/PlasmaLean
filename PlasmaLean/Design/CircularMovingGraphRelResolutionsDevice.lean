/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatRuns
public import PlasmaLean.Design.CircularMovingGraphRelPeaksReduction

/-! # Instantaneous section current throughout the active ten-second pulse -/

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
open scoped ContDiff ENNReal

open Conduction Conduction.PlanarResponse.Opening



namespace Conduction.PlanarResponse.Opening

/-- Only the size of the local patch and its transversality enter the cost. -/
def peakInventory (R K : ℝ) := Transit.Heat.thinCost R (snapshotCost (R+1) K)

theorem narrow_stock : NarrowStock peakInventory := by
  intro τ β w c x y ε par P₀ R₀ N Q D L d₀ F hi α prep active scale amp budget r ex
    u pu hu j side q K a R pr
  obtain ⟨δ,pδ,bd⟩ := ex.thin_snapshots prep.bd prep.large side q a R pr active
  filter_upwards [bd,hu.eventually_le_const pδ] with n hn h z hz t ht
  exact hn z hz t ht _ ⟨pu n,h⟩

end Conduction.PlanarResponse.Opening

/-- For strictly positive scattering the launch and dilation bounds
can be fixed before the resolution, offset and observation time. -/
theorem ten_second_peak (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    PeakDevices τ b :=
  ten_second_peak_of_narrow τ b pt pb (A := peakInventory)
    (fun _ _ => Conduction.Transit.Heat.thinCost_nonneg _ _) narrow_stock


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
