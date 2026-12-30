/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSide

/-! # Signed kinetic tests for one orientation of a crossing -/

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

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

/-- The Eulerian requirement for a directional count. The smooth tests
are carried by the actual kinetic chamber. Their spatial weights tend to
the inner indicator at every point off the boundary. Positive direction
corresponds to an outward passage. -/
def Approx (D A : Set Space) (y : SI.System W) (i : Fin 4) (σ C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ u ∈ tests y i,
    (∀ s ∈ chamber D y i 0 10, u.1 s ∈ Icc (0:ℝ) 1) ∧
    ∃ χ : ℕ → Space → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n x, χ n x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∉ frontier A,
        Tendsto (fun n => χ n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))) ∧
      ∀ᶠ n in atTop,
        C-ε ≤ -σ * (∫ s, flow i (χ n) u s ∂occupied D y i 0 10)

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
