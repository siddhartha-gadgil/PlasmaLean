/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryWeighted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueScale

/-! # Additive readings for a preparation collar split by the credited plasma -/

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

/-- A space cut commutes with the integral over a time prefix. -/
theorem split_meter (r : Physical d L hi α K) {B : ℝ}
    (g : Operation.Meter b.P (b.P.A + 10 * b.N) L B G)
    (ht : t ∈ Icc 0 10) (m : MeasurableSet A) (D : Set Space) :
    (∫ s in (0:ℝ)..t, ∫ z in D, G (r.cells s z)) =
    (∫ s in (0:ℝ)..t, ∫ z in A ∩ D, G (r.cells s z)) +
    (∫ s in (0:ℝ)..t, ∫ z in Aᶜ ∩ D, G (r.cells s z)) := by
  rw [← intervalIntegral.integral_add (meter_interval r g ht _) (meter_interval r g ht _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← Measure.restrict_restrict m,← Measure.restrict_restrict m.compl]
  exact (integral_add_compl m (meter_space r g s).integrableOn).symm

theorem split_deposit (r : Physical d L hi α K) (m : MeasurableSet A)
    (a : MeasurableSet U) (ht : t ∈ Icc 0 10) :
    alphaEnergy v.a.p r.cells univ t =
      alphaEnergy v.a.p r.cells Aᶜ t +
      alphaEnergy v.a.p r.cells (A ∩ U) t + alphaEnergy v.a.p r.cells (A \ U) t := by
  have g := Operation.deposit_meter (P:=b.P) (L:=L) v.a.p b.box
  have i := split_meter r g ht m univ
  have j := split_meter r g ht a A
  rw [inter_univ,inter_univ] at i
  rw [inter_comm U,inter_comm Uᶜ] at j
  unfold alphaEnergy alphaRate
  rw [sdiff_eq,i,j]
  ring

/-- Include the exact reaction count on the part of the collar within
the scaled reference plasma. -/
theorem Readings.collar_credit (o : Readings r y η) (mw : MeasurableSet W)
    (ht : t ∈ Icc 0 10) :
    referenceYield x y Λ (expand Λ W)ᶜ t - η * t +
      Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t ≤
      Stability.burn v.a.p b.P r.cells (scaledOuter v.v Λ) t := by
  let D := (expand Λ W)ᶜ ∩ scaledOuter v.v Λ
  have e := (abs_le.mp (o.burn (show D ⊆ _ from inter_subset_left) ht)).1
  have p : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  have a : referenceYield x y Λ D t = referenceYield x y Λ (expand Λ W)ᶜ t := by
    unfold referenceYield D
    rw [inter_assoc, inter_eq_right.mpr p, inter_assoc _ _ (_ \ _),
      inter_eq_right.mpr sdiff_subset]
  rw [a] at e
  have m : MeasurableSet (expand Λ W) := mw.preimage (by fun_prop)
  have j : Stability.burn v.a.p b.P r.cells (scaledOuter v.v Λ) t =
      Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t +
      Stability.burn v.a.p b.P r.cells D t :=
    split_meter r (Operation.events_meter v.a.p b.box) ht m _
  linarith only [e,j]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
