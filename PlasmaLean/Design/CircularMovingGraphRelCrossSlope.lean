/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockEvents

/-! # An approximate subadditivity criterion for one-sided slopes -/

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


namespace Grey


namespace Aperture


/-- A bound at every sufficiently small scale can be compared to
the lower limit by letting the second scale shrink first. -/
theorem slope_limit {f : ℝ → ℝ} {K : ℝ}
    (bound : ∀ᶠ h in 𝓝[>] (0:ℝ), f h ∈ Icc 0 K)
    (refine : ∀ e : ℝ, 0 < e → ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), f s ≤ f u + e) :
    Tendsto f (𝓝[>] 0) (𝓝 (liminf f (𝓝[>] 0))) := by
  have high := isBoundedUnder_of_eventually_le (bound.mono fun _ h => h.2)
  have low := isBoundedUnder_of_eventually_ge (bound.mono fun _ h => h.1)
  refine tendsto_order.2 ⟨fun _ h => eventually_lt_of_lt_liminf h low,?_⟩
  intro b hb
  obtain ⟨a,ha,ab⟩ := exists_between hb
  filter_upwards [refine _ (sub_pos.mpr ha)] with s hs
  have k : f s - (a - liminf f (𝓝[>] 0)) ≤ liminf f (𝓝[>] 0) :=
    le_liminf_of_le (IsBounded.isCobounded_ge high) (hs.mono fun _ v => sub_le_iff_le_add.mpr v)
  linarith only [k,ab]

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
