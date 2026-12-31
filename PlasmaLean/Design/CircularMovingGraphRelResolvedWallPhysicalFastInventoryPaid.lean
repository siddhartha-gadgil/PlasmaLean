/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryInvoice

/-! # Heat reserve and paid gain with the regional collar budget -/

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


variable {r : Physical d L hi α K}

/-- The heat reserve in SI counts, with the two regional weights. -/
theorem Readings.weighted_si (o : Readings r y η) (mw : MeasurableSet W) (p :
    0.00004 * inventorySize x J ε w Λ S + Λ^3 * collarBill v W + 3503 * η <
      0.0111 * referenceStock v Λ (expand Λ W)ᶜ) (ht : t ∈ Icc 0 10)
    (i : alphaEnergy v.a.p r.cells univ t ≤ alphaEnergy v.a.p r.cells (expand Λ W)ᶜ t +
        3500 * Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t +
        (Λ^3 * collarBill v W + 2*η) * t) :
    0.00004 * Setup.particles r.cells 2 * t ≤
      3500 * Accounts.events v.a.p b.P r.cells
        (Dilation.back SI.light ⁻¹' scaledOuter v.v Λ) t -
        Accounts.deposited v.a.p r.cells univ t := by
  have m : MeasurableSet (scaledOuter v.v Λ) := v.v.dom.oo.measurableSet.preimage
    (by unfold Dilation.back; fun_prop)
  rw [particles r]
  erw [Accounts.events_eq m,Accounts.deposited_eq (E₀:=univ) MeasurableSet.univ]
  have a := reference_reserve x y Λ (expand Λ W)ᶜ ht
  have j := o.collar_credit mw ht
  have k := (abs_le.mp (o.deposited Subset.rfl ht)).2
  have q : 0.00004 * inventorySize x J ε w Λ S * t ≤
      3500 * Stability.burn v.a.p b.P r.cells (scaledOuter v.v Λ) t -
        alphaEnergy v.a.p r.cells univ t := by
    linarith only [a,j,k,i,mul_le_mul_of_nonneg_right p.le ht.1]
  linarith only [mul_le_mul_of_nonneg_left q Accounts.unit_pos.le]

/-- For any fixed strict launch margin, high scattering of the five charged
species suffices for paid gain and a reserve over every time prefix. -/
theorem Controlled.weighted_paid (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (p : Surplus d y) (q : WeightedReserve d) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), Funded r := by
  let A := 17589 * referenceYield x y Λ (expand Λ W)ᶜ 10 -
    16.398 * (50 * inventorySize x J ε w Λ S)
  let B := 0.0111 * referenceStock v Λ (expand Λ W)ᶜ -
    (0.00004 * inventorySize x J ε w Λ S + Λ^3 * collarBill v W)
  have a : 0 < A := sub_pos.mpr p
  have b' : 0 < B := sub_pos.mpr q
  obtain ⟨η,e,j⟩ := exists_between
    (lt_min (div_pos a (by norm_num : (0:ℝ) < 175890)) (div_pos b' (by norm_num : (0:ℝ) < 3503)))
  obtain ⟨g⟩ := radials b cover h.room fl hi
  obtain ⟨H,k,u⟩ := f.rates h g mw e
  obtain ⟨L₀,_,j₀⟩ := f.collar_invoice h fl bw mw e
  refine ⟨max H L₀,k.trans_le (le_max_left ..),?_⟩
  intro α n l K r
  have t := u α n (fun i a => (max_le_iff.mp (l i a)).1) r
  have v₀ := j₀ α n (fun i a => (max_le_iff.mp (l i a)).2) r
  have c := (lt_min_iff.mp j).1
  have m := (lt_min_iff.mp j).2
  unfold A at c
  unfold B at m
  obtain ⟨x,y⟩ := t.gain (by linarith only [c])
  exact ⟨x,y,fun _ ht => t.weighted_si mw (by linarith only [m]) ht (v₀ _ ht)⟩


end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
