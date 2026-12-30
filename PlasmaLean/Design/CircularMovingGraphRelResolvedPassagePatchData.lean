/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidNormal

/-! # A regular observation patch on a magnetic surface -/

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

/-- A regular zero of the localized height and a compact observation
within the collar. Nearby zeros belong to the surface being counted. -/
structure Patch (k : Collar B) (U : Set Space) where
  m : Mask k
  η : Space → ℝ
  smooth : ContDiff ℝ ∞ η
  range : ∀ x, η x ∈ Icc (0:ℝ) 1
  compact : HasCompactSupport η
  support : tsupport η ⊆ k.strip (k.δ/2)
  origin : Space
  one : ∀ᶠ z in 𝓝 origin, η z = 1
  zero : m.localize k.h origin = 0
  regular : Rapid.normal m origin ≠ 0
  near : ∃ r > (0:ℝ), ∀ z ∈ cthickening r (tsupport η),
    m.localize k.h z = 0 → z ∈ U

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
