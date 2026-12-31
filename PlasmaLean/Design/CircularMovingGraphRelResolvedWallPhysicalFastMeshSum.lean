/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshSlope

/-! # Uniform control of the sum of all first derivatives -/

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

namespace Fast
open Mollifier.Residual
variable {R r h : ℝ} {O : Set Space} {Z : Finset Space} {E : Space → Set Space}


theorem mesh_slope (p : 0 < r) (m : ∀ i ∈ Z, MeasurableSet (E i))
    (d : (Z : Set Space).PairwiseDisjoint E) (z : Space) :
    ∑ i ∈ Z, ‖fderiv ℝ (Mollifier.fraction r (E i)) z‖ ≤ kernelL1 / r := by
  let D := closedBall z (2*r)
  let B := fun i => E i ∩ D
  have t : volume D ≠ ⊤ := measure_closedBall_lt_top.ne
  have l : (Z : Set Space).PairwiseDisjoint B := d.mono (fun _ => inter_subset_left)
  have a (i) (k : i ∈ Z) : MeasurableSet (B i) := (m i k).inter measurableSet_closedBall
  have s : (⋃ i ∈ Z, B i) ⊆ D := iUnion₂_subset fun _ _ => inter_subset_right
  have j := measureReal_mono s t
  rw [measureReal_biUnion_finset l a
    (fun _ _ => ne_top_of_le_ne_top t (measure_mono inter_subset_right))] at j
  refine (Finset.sum_le_sum (s:=Z) (fun i k => fraction_slope p (m i k) z)).trans ?_
  rw [← Finset.mul_sum]
  have v := slope_pos
  apply (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ kernelSlope / r^4)).trans_eq
  rw [show D = closedBall z (2*r) from rfl,
    volume.addHaar_real_closedBall z (show 0 ≤ 2*r by positivity),dimension]
  unfold kernelL1
  field_simp
  ring

theorem mesh_total (p : 0 < r) (m : ∀ i ∈ Z, MeasurableSet (E i))
    (d : (Z : Set Space).PairwiseDisjoint E) (z : Space) :
    ∑ i ∈ Z, Mollifier.fraction r (E i) z =
      Mollifier.fraction r (⋃ i ∈ Z, E i) z := by
  exact (integral_biUnion_finset Z m d (fun _ _ => (Mollifier.shift p z).integrableOn)).symm

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
