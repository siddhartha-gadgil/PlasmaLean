/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueCollar
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureSI

/-! # A fixed launch test for funding every prefix of the pulse -/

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
variable {r : Physical d L hi α K} {s : ℝ}

/-- Count the entire launch and charge the worst-case heating rate on the
whole correction region. Only unmodified fuel provides a credit. -/
def Reserve (_d : Loaded b W S w Λ) : Prop :=
  0.00004 * inventorySize x J ε w Λ S + 105000 * (Λ ^ 3 * volume.real W) <
    0.0111 * referenceStock v Λ (expand Λ W)ᶜ

theorem Readings.reserve (o : Readings r y η)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) (p :
    0.00004 * inventorySize x J ε w Λ S + 105000 * (Λ ^ 3 * volume.real W) + 3501 * η <
      0.0111 * referenceStock v Λ (expand Λ W)ᶜ) (ht : t ∈ Icc 0 10) :
    0.00004 * inventorySize x J ε w Λ S * t ≤
      3500 * Stability.burn v.a.p b.P r.cells (scaledOuter v.v Λ) t -
        alphaEnergy v.a.p r.cells univ t := by
  have a := reference_reserve x y Λ (expand Λ W)ᶜ ht
  have j := o.interior ht
  have k := (abs_le.mp (o.deposited Subset.rfl ht)).2
  have e := collar_debit r bw mw ht
  linarith only [a,j,k,e,mul_le_mul_of_nonneg_right p.le ht.1]

theorem particles (r : Physical d L hi α K) :
    Setup.particles r.cells 2 = Accounts.unit * inventorySize x J ε w Λ S := by
  rw [Setup.particles_eq d.length]
  change 10^20 * (SI.light * Λ)^3 * Stability.electrons r.cells Λ = _
  rw [launch_count d r.traces,Accounts.unit,mul_pow]
  have j := d.length
  field_simp

theorem Readings.reserve_si (o : Readings r y η)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) (p :
    0.00004 * inventorySize x J ε w Λ S + 105000 * (Λ ^ 3 * volume.real W) + 3501 * η <
      0.0111 * referenceStock v Λ (expand Λ W)ᶜ) (ht : t ∈ Icc 0 10) :
    0.00004 * Setup.particles r.cells 2 * t ≤
      3500 * Accounts.events v.a.p b.P r.cells
        (Dilation.back SI.light ⁻¹' scaledOuter v.v Λ) t -
        Accounts.deposited v.a.p r.cells univ t := by
  have m : MeasurableSet (scaledOuter v.v Λ) := v.v.dom.oo.measurableSet.preimage
    (by unfold Dilation.back; fun_prop)
  rw [particles r]
  erw [Accounts.events_eq m,Accounts.deposited_eq (E₀:=univ) MeasurableSet.univ]
  linarith only [mul_le_mul_of_nonneg_left (o.reserve bw mw p ht) Accounts.unit_pos.le]

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
