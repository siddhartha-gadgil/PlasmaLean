/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreBill

/-! # Payment with fuel and cohort conversion bounds -/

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



/-- At unit launch density, the interior coefficient drops to
3.449 after the burn credit and the outer one to 146.844. -/
def HeldReserve (_d : Loaded b W S w Λ) (A : Set Space) (N : ℝ) : Prop :=
  0.00004 * inventorySize x J ε w Λ S + Λ^3 * regionBill v W A (heldIn N) (heldOut N) <
    0.0111 * referenceStock v Λ (expand Λ W)ᶜ

theorem Controlled.held_invoice (f : Controlled d L hi) (h : Chamber d L hi)
    (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (ma : MeasurableSet A) (quiet : Quiet d A) {N : ℝ} (fuel : FuelLimit d N) :
    Invoice d L hi (Λ^3 * regionBill v W A (heldIn N) (heldOut N)) :=
  f.regional_cost h fl bw mw ma quiet (fun _ => f.held_billed h fl fuel)

theorem Controlled.held_paid (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (ma : MeasurableSet A) (quiet : Quiet d A) {N : ℝ} (fuel : FuelLimit d N)
    (p : Surplus d y) (q : HeldReserve d A N) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), Funded r :=
  f.bill_paid h cover fl mw p q (f.held_invoice h fl bw mw ma quiet fuel)

theorem regional_exterior (v : Device τ β) (W E : Set Space) (I O : ℝ) :
    regionBill v W ((W \ outsideRegion v) \ E) I O =
      I * volume.real (W ∩ outsideRegion v) +
      O * volume.real ((W \ outsideRegion v) ∩ E) := by
  have h : (W ∩ outsideRegion v) \ ((W \ outsideRegion v) \ E) =
      W ∩ outsideRegion v := by ext z; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  have j : (W \ outsideRegion v) \ ((W \ outsideRegion v) \ E) =
      (W \ outsideRegion v) ∩ E := by ext z; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  rw [regionBill,h,j]

theorem regional_outside (v : Device τ β) (W : Set Space) (I O : ℝ) :
    regionBill v W (outsideRegion v)ᶜ I O =
      I * volume.real (W ∩ outsideRegion v) := by
  have h : (W ∩ outsideRegion v) \ (outsideRegion v)ᶜ = W ∩ outsideRegion v := by
    ext z
    simp
  have j : (W \ outsideRegion v) \ (outsideRegion v)ᶜ = ∅ := by
    ext z
    simp
  rw [regionBill,h,j]
  simp

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
