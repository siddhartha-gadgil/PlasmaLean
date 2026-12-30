/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticFraction

/-! # A lower count of distinct visitors -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint

/-- Lower bound on the number of active histories reaching the marked
surface, relative to the launch population in the designated region. -/
def Floor (R : Measure Book) (U H : Set Space) (ℓ f : ℝ) : Prop :=
  ENNReal.ofReal f * R (Crossing.residents (Gross.region H ℓ) 0) ≤ R (reaching U ℓ)

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
