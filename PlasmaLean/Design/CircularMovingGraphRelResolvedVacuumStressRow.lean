/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTransport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSign
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateNumber

/-! # Pressure and velocity stress rows in a fixed direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

/-- The momentum stress, including the trace of the full correction. -/
def pRow (Y : Data) (e z : Space) := Y.pressure z • e + Y.stress z e

theorem response_projection (b : Mixture) (Y : Data) {e : Space} (u : ‖e‖ = 1) (z : Space) :
    ⟪Velocity.stress b Y e z - ZB b (Y.scale z) • pRow Y e z,e⟫ =
      (Z b (Y.scale z) - ZB b (Y.scale z)) * (Y.pressure z + thirdTrace (Y.stress z)) +
      (Z₂ b (Y.scale z) - ZB b (Y.scale z)) * (⟪Y.stress z e,e⟫ - thirdTrace (Y.stress z)) := by
  simp only [Velocity.stress,row,Velocity.isotropic,pRow,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,u]
  ring

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
