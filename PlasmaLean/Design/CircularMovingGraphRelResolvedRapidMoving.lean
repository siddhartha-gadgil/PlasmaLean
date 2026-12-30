/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTarget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMoving

/-! # A contact bound with moving electric and magnetic fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

/-- In a collar with a reference field, the additive force discrepancy
has a price inversely proportional to the square root of the scattering
amplitude. No pointwise bound on either measured field is required. -/
def Moving (k : Collar B) (i : Fin 4) (P L : ℝ) : Prop :=
  ∀ {W D U : Set Space} {y : SI.System W} {R : Measure Book} {ℓ t r : ℝ},
    Cuts.Regular D → U ⊆ k.sheet → Gross.Tree.Kinetic.Process D y i R →
    1 ≤ ℓ → 1 ≤ t → 0 < r → L ≤ Real.sqrt t * (ℓ*r) → 10*r < k.δ →
    (∀ s : Phase, frequency y i s = t/‖s.2.2‖^3) →
    (∀ᵐ s ∂Gross.Tree.Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P) →
    (∀ᵐ s ∂occupied D y i 0 10, s ∈ zoneCap k ℓ P) →
    R.real (reaching U ℓ) ≤ R.real (arriving (shell k ℓ r)) +
      (Occupation.Variable.total D y (shell k ℓ r) i 0 +
       (Real.sqrt t)⁻¹ * Occupation.Variable.exposure B ℓ D y (shell k ℓ r) i)

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
