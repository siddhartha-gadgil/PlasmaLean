/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityWeakSquare

/-! # Restrictions of a spacetime integral to measurable sets of times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability


open Pulse

/-- Spatial integral of a single phase-space slice. -/
def slice (b : Space) (d L : ℝ) (f : Spacetime × Space → ℝ) (t : ℝ) :=
  ∫ x in ball b d, ∫ p, f (WithLp.toLp 2 (t,x),p) ∂Average.ν L

variable {b : Space} {T d L : ℝ} {f : Spacetime × Space → ℝ}

/-- Fubini's theorem in the space-time coordinates of the sample. -/
theorem slices (i : Integrable f (coneMeasure T b d L)) :
    Integrable (slice b d L f) (volume.restrict (Ioo 0 T)) ∧
    (∫ t in Ioo 0 T, slice b d L f t) = ∫ y, f y ∂coneMeasure T b d L := by
  have im := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding
  have j := (window_preserves.integrable_comp_emb im).mpr i.integral_prod_left
  refine ⟨j.integral_prod_left,?_⟩
  rw [coneMeasure,integral_prod _ i,← window_preserves.integral_comp im]
  exact (integral_prod _ j).symm

/-- Restricting to arbitrary measurable time sets gives a slice
estimate without taking the liminf at an exceptional single time. -/
theorem sliced (i : Integrable f (coneMeasure T b d L)) {D : Set ℝ} (m : MeasurableSet D) :
    (∫ t in D, slice b d L f t ∂volume.restrict (Ioo 0 T)) =
      ∫ y in {y : Spacetime × Space | y.1.fst ∈ D}, f y ∂coneMeasure T b d L := by
  let E := {y : Spacetime × Space | y.1.fst ∈ D}
  have me : MeasurableSet E :=
    m.preimage (show Continuous (fun y : Spacetime × Space => y.1.fst) by fun_prop).measurable
  rw [← integral_indicator m,← integral_indicator me,← (slices (i.indicator me)).2]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ D <;> simp [slice,E,h,Set.indicator]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
