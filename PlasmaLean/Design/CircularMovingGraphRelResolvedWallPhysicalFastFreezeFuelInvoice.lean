/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelDiscount

/-! # An invoice from independent interior and exterior price bounds -/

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



def regionBill (v : Device τ β) (W A : Set Space) (I O : ℝ) :=
  I * volume.real ((W ∩ outsideRegion v) \ A) +
    O * volume.real ((W \ outsideRegion v) \ A)

variable {I O : ℝ}

theorem regional_scale (v : Device τ β) (a : 0 < Λ) (mw : MeasurableSet W) (ma : MeasurableSet A) :
    I * volume.real ((expand Λ W ∩ scaledOuter v.v Λ) \ expand Λ A) +
      O * volume.real ((expand Λ W \ scaledOuter v.v Λ) \ expand Λ A) =
      Λ^3 * regionBill v W A I O := by
  have m : MeasurableSet (outsideRegion v) := v.v.dom.oo.measurableSet
  change I * volume.real (expand Λ ((W ∩ outsideRegion v) \ A)) +
      O * volume.real (expand Λ ((W \ outsideRegion v) \ A)) = _
  rw [Setup.scaled_volume a ((mw.inter m).diff ma),
    Setup.scaled_volume a ((mw.diff m).diff ma),regionBill]
  ring

/-- A joint estimate for both parts of the collar at all times from launch.
The neutron rate is free. -/
theorem Controlled.regional_invoice (f : Controlled d L hi) (h : Chamber d L hi)
    (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (ma : MeasurableSet A) (quiet : Quiet d A)
    (v₁ : ∀ D : Set Space, MeasurableSet D → volume D ≠ ⊤ → Regional d L hi D I O) :
    ∃ H > (0 : ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      alphaEnergy v.a.p r.cells univ t ≤ alphaEnergy v.a.p r.cells (expand Λ W)ᶜ t +
        3500 * Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t +
        (Λ^3 * regionBill v W A I O + 2*η) * t := by
  have m : MeasurableSet (expand Λ W) := mw.preimage (by fun_prop)
  have p : MeasurableSet (scaledOuter v.v Λ) := Sharp.outer_meas v Λ
  have i := expand_bounded d.length bw
  obtain ⟨A₁,a,u⟩ := f.regional_budget h fl ma quiet v₁ (m.inter p)
    (i.subset inter_subset_left).measure_lt_top.ne
  obtain ⟨B,_,z⟩ := f.regional_budget h fl ma quiet v₁ (m.diff p)
    (i.subset sdiff_subset).measure_lt_top.ne
  refine ⟨max A₁ B,a.trans_le (le_max_left ..),?_⟩
  intro η e α q l K r t ht
  have j := (u η e α q (fun i s =>
    (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (l i s)) r t ht).2
  have k := (z η e α q (fun i s =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (l i s)) r t ht).1
  rw [← regional_scale v d.length mw ma,split_deposit r m p ht]
  linarith only [j,k]



theorem Controlled.regional_cost (f : Controlled d L hi) (h : Chamber d L hi)
    (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (ma : MeasurableSet A) (quiet : Quiet d A)
    (v₁ : ∀ D : Set Space, MeasurableSet D → volume D ≠ ⊤ → Regional d L hi D I O) :
    Invoice d L hi (Λ^3 * regionBill v W A I O) := by
  obtain ⟨H,j,k⟩ := f.regional_invoice h fl bw mw ma quiet v₁
  intro η e
  have i : min η 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min e one_pos,min_le_right ..⟩
  have t := i.1
  refine ⟨H / (min η 1)^2,by positivity,?_⟩
  intro α a b K r t u
  refine (k _ i α a b r t u).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))) u.1)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
