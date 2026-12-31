/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryBillRate

/-! # Simultaneous quantitative heat debits within and outside credited regions -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

/-- In any fixed measurable regional cut, the event-weighted budget and
both volume consequences hold uniformly over every time prefix. -/
theorem billed_rate {A : Set Space} (m : MeasurableSet A) (a : volume A ≠ ⊤)
    (c : Charged.Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) :
    ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        let A₀ := alphaEnergy v.a.p r.cells A t
        let R₀ := Stability.burn v.a.p b.P r.cells A t
        A₀ ≤ 3900 * R₀ + η*t ∧
        A₀ ≤ (2636.4 * volume.real A + η)*t ∧
        A₀ - 3500 * R₀ ≤ (270.4 * volume.real A + η)*t := by
  obtain ⟨H,j,k⟩ := birth_budget_rate m a c h f
  refine ⟨H,j,?_⟩
  intro η e α p q K r t ht
  have w := (k η e α p q r t ht).trans (add_le_add_left (born_le r A ht) _)
  have z := burn_le r a ht
  exact ⟨w,by linarith only [w,z],by linarith only [w,z]⟩

end Inventory

namespace Charged

/-- A joint estimate for both parts of the collar at all times from launch.
The neutron rate is free. -/
theorem Controlled.invoice_rate (f : Controlled d L hi) (h : Chamber d L hi)
    (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W) :
    ∃ H > (0 : ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      alphaEnergy v.a.p r.cells univ t ≤ alphaEnergy v.a.p r.cells (expand Λ W)ᶜ t +
        3500 * Stability.burn v.a.p b.P r.cells (expand Λ W ∩ scaledOuter v.v Λ) t +
        (Λ^3 * collarBill v W + 2*η) * t := by
  have m : MeasurableSet (expand Λ W) := mw.preimage (by fun_prop)
  have p : MeasurableSet (scaledOuter v.v Λ) := Sharp.outer_meas v Λ
  have i := expand_bounded d.length bw
  obtain ⟨A,a,u⟩ := Inventory.billed_rate (m.inter p)
    (i.subset inter_subset_left).measure_lt_top.ne f h fl
  obtain ⟨B,_,z⟩ := Inventory.billed_rate (m.diff p)
    (i.subset sdiff_subset).measure_lt_top.ne f h fl
  refine ⟨max A B,a.trans_le (le_max_left ..),?_⟩
  intro η e α q l K r t ht
  have j := (u η e α q (fun i s =>
    (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (l i s)) r t ht).2.2
  have k := (z η e α q (fun i s =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (l i s)) r t ht).2.1
  rw [← scale_bill v d.length mw,split_deposit r m p ht]
  linarith only [j,k]


end Charged
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
