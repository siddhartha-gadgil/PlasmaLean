/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryPaid

/-! # Removing cold regions from the preparation reserve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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



/-- A fixed set in the unscaled coordinates of the device. The criterion is
on the actual launch count, without any reference to a subsequent solution. -/
def Quiet (d : Loaded b W S w Λ) (A : Set Space) : Prop :=
  ∀ᵐ z ∂volume, z ∈ expand Λ A → rawCount (atPoint d.profile.data.total z) 2 ≤ 0.6

/-- Charge only those parts of the collar outside the prescribed quiet set. -/
def discountBill (v : Device τ β) (W A : Set Space) :=
  270.4 * volume.real ((W ∩ outsideRegion v) \ A) +
  2636.4 * volume.real ((W \ outsideRegion v) \ A)

/-- Reserve condition for an arbitrary quiet set, possibly meeting either side. -/
def Discounted (_d : Loaded b W S w Λ) (A : Set Space) : Prop :=
  0.00004 * inventorySize x J ε w Λ S + Λ^3 * discountBill v W A <
    0.0111 * referenceStock v Λ (expand Λ W)ᶜ

theorem discount_empty (d : Loaded b W S w Λ) :
    Quiet d ∅ ∧ (Discounted d ∅ ↔ WeightedReserve d) := by
  simp [Quiet,expand,Discounted,discountBill,WeightedReserve,collarBill]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
