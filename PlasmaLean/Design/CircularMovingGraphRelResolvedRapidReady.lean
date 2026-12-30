/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidCost
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTransfer

/-! # A strip of physical width proportional to the inverse square root of the rate -/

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

/-- The weight approximates the speed multiplier divided by twice the
scattering frequency. Its gradient pairs to zero with the Lorentz force
in the shielded collar. The length constant is independent of the rate,
the realization and the physical vessel scale. -/
theorem ready (k : Collar B) (c : Smooth k) (a : IsCompact (closure k.Ω))
    (i : Fin 4) {P : ℝ} (p : 0 ≤ P) :
    ∃ L > (0:ℝ), Ready k i P L := by
  obtain ⟨m⟩ := mask_exists k a
  obtain ⟨C,b⟩ := bounds m c a
  refine ⟨threshold C P i,one_pos.trans_le (constants b.positive p i).1,?_⟩
  intro W y ℓ t r l q v h j g f
  have u := band k b.positive p l q v h j
  refine ⟨sensor m ℓ i t y,sensor_mem m ℓ i t y c (one_pos.trans_le q),
    fun _ d w => at_zero b u d w,?_,fun s z => cost b u c g (f s) z⟩
  intro s z d
  exact (inside b u (d.le.trans_eq (by ring : 4*r^2 = (2*r)^2)) z).1

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
