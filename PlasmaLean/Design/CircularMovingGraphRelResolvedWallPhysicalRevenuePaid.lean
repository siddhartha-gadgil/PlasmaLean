/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueFamily
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw

/-! # All-time heat funding with unrestricted nonnegative neutron rate -/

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

def Funded (r : Physical d L hi α K) : Prop :=
  Stability.Absorbed Λ r.cells (Stability.released v.v Λ v.a.p b.P r.cells 10) ∧
      16.398 < 17589 * Fusion.keV *
        (10^20 * (SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b.P r.cells 10) /
        (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) ∧
    ∀ t ∈ Icc (0 : ℝ) 10, 0.00004 * Setup.particles r.cells 2 * t ≤
      3500 * Accounts.events v.a.p b.P r.cells
        (Dilation.back SI.light ⁻¹' scaledOuter v.v Λ) t -
        Accounts.deposited v.a.p r.cells univ t

theorem Controlled.paid (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (p : Surplus d y) (q : Reserve d) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), Funded r := by
  let A := 17589 * referenceYield x y Λ (expand Λ W)ᶜ 10 -
    16.398 * (50 * inventorySize x J ε w Λ S)
  let B := 0.0111 * referenceStock v Λ (expand Λ W)ᶜ -
    (0.00004 * inventorySize x J ε w Λ S + 105000 * (Λ ^ 3 * volume.real W))
  have a : 0 < A := sub_pos.mpr p
  have b' : 0 < B := sub_pos.mpr q
  obtain ⟨η,e,j⟩ := exists_between
    (lt_min (div_pos a (by norm_num : (0:ℝ) < 175890)) (div_pos b' (by norm_num : (0:ℝ) < 3501)))
  obtain ⟨g⟩ := radials b cover h.room fl hi
  obtain ⟨H,k,u⟩ := f.rates h g mw e
  refine ⟨H,k,?_⟩
  intro α n l K r
  have t := u α n l r
  have c := (lt_min_iff.mp j).1
  have m := (lt_min_iff.mp j).2
  unfold A at c
  unfold B at m
  obtain ⟨x,y⟩ := t.gain (by linarith only [c])
  exact ⟨x,y,fun _ ht => t.reserve_si bw mw (by linarith only [m]) ht⟩

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
