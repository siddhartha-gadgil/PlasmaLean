/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchData

/-! # Agreement of the two sides of a patch with the physical region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

variable {B : Space → Space}

/-- On the whole buffered observation patch, off the boundary, positive height
labels one side of the region, with a consistent but unspecified orientation. -/
def PairedSide {k : Collar B} {U : Set Space} (p : Patch k U) (T : Set Space) : Prop :=
  ∃ r > (0:ℝ), ∀ x ∈ cthickening r (tsupport p.η), ∀ y ∈ cthickening r (tsupport p.η),
    x ∉ frontier T → y ∉ frontier T →
    ((0 < p.m.localize k.h x ↔ 0 < p.m.localize k.h y) ↔ (x ∈ T ↔ y ∈ T))

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
