/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticMeasured

/-! # An occupation test for rapid angular scattering -/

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

/-- A detector priced by the unweighted occupation time in its strip. -/
structure Probe (k : Collar B) (i : Fin 4) (y : SI.System W)
    (ℓ P r : ℝ) (u : Jet Phase) : Prop where
  mem : u ∈ tests y i
  contact : ∀ s : Phase, k.Zero (ℓ⁻¹ • s.2.1) → ‖s.2.2‖ ≤ P → u.1 s ≤ r^2
  entries : ∀ s ∈ zoneCap k ℓ P, u.1 s < 4*r^2 → s.2.1 ∈ shell k ℓ r
  cost : ∀ s ∈ zoneCap k ℓ P, Maximal.collarCost y i u (r^2) s ≤
    Occupation.charge y (shell k ℓ r) i 1 0 0 s

/-- A single length constant valid for all scattering strengths at least one. -/
def Ready (k : Collar B) (i : Fin 4) (P L : ℝ) : Prop :=
  ∀ {W : Set Space} {y : SI.System W} {ℓ t r : ℝ},
    1 ≤ ℓ → 1 ≤ t → 0 < r → L ≤ Real.sqrt t * (ℓ*r) → 10*r < k.δ →
    Aligned k y ℓ → (∀ s : Phase, frequency y i s = t/‖s.2.2‖^3) →
    ∃ u, Probe k i y ℓ P r u

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
