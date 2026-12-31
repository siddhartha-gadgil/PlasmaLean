/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureBand

/-! # Linear layer bounds for physical targets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
namespace WallPhysical.Fast.Skin
variable {τ β : ℝ}

/-- In physical coordinates, a common upper bound for the volumes of
all sufficiently thin open neighbourhoods of the target. -/
def Linear (U : Set Space) : Prop :=
  ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) a,
    volume.real (thickening r U) ≤ C*r ∧ volume (thickening r U) ≠ ⊤

end WallPhysical.Fast.Skin
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
