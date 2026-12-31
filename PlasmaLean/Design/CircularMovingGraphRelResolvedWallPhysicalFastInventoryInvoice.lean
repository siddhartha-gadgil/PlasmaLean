/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventorySplit

/-! # Reference-volume cost for the two parts of a preparation collar -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}


/-- Inside the original plasma each event receives the 3500 keV credit.
Outside, the full production ceiling is retained. -/
def collarBill (v : Device τ β) (W : Set Space) :=
  270.4 * volume.real (W ∩ outsideRegion v) +
  2636.4 * volume.real (W \ outsideRegion v)

/-- A static test on the actual electron inventory and the collar volumes. -/
def WeightedReserve (_d : Loaded b W S w Λ) : Prop :=
  0.00004 * inventorySize x J ε w Λ S + Λ^3 * collarBill v W <
    0.0111 * referenceStock v Λ (expand Λ W)ᶜ

theorem scale_bill (v : Device τ β) (a : 0 < Λ) (mw : MeasurableSet W) :
    270.4 * volume.real (expand Λ W ∩ scaledOuter v.v Λ) +
      2636.4 * volume.real (expand Λ W \ scaledOuter v.v Λ) =
      Λ^3 * collarBill v W := by
  have m : MeasurableSet (outsideRegion v) := v.v.dom.oo.measurableSet
  change 270.4 * volume.real (expand Λ (W ∩ outsideRegion v)) +
      2636.4 * volume.real (expand Λ (W \ outsideRegion v)) = _
  rw [Setup.scaled_volume a (mw.inter m),Setup.scaled_volume a (mw.diff m),collarBill]
  ring

/-- A joint estimate for both parts of the collar at all times from launch.
The neutron rate is free. -/
theorem Controlled.collar_invoice (f : Controlled d L hi) (h : Chamber d L hi)
    (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W) (e : 0 < η) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      alphaEnergy v.a.p r.cells univ t ≤ alphaEnergy v.a.p r.cells (expand Λ W)ᶜ t +
        3500 * Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t +
        (Λ^3 * collarBill v W + 2*η) * t := by
  have m : MeasurableSet (expand Λ W) := mw.preimage (by fun_prop)
  have p : MeasurableSet (scaledOuter v.v Λ) := Sharp.outer_meas v Λ
  have i := expand_bounded d.length bw
  obtain ⟨A,a,u⟩ := Inventory.billed (m.inter p)
    (i.subset inter_subset_left).measure_lt_top.ne f h fl e
  obtain ⟨B,_,z⟩ := Inventory.billed (m.diff p)
    (i.subset sdiff_subset).measure_lt_top.ne f h fl e
  refine ⟨max A B,a.trans_le (le_max_left ..),?_⟩
  intro α q l K r t ht
  have j := (u α q (fun i s => (max_le_iff.mp (l i s)).1) r t ht).2.2
  have k := (z α q (fun i s => (max_le_iff.mp (l i s)).2) r t ht).2.1
  rw [← scale_bill v d.length mw,split_deposit r m p ht]
  linarith only [j,k]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
