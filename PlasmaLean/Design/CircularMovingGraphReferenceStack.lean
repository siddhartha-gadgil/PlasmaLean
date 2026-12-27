/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBaseJumpStack

/-! # Reference stack data on both oriented faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl
open scoped Classical

namespace Persist.GraphMetric

/-- Fixed vacuum and jump data on the same two oriented faces. -/
structure ReferenceStack (i o : CurvedFace) (l μ p q : ℝ) (U V D : Set Space) : Prop where
  pi : ∀ a b, 0 < i.R a b
  po : ∀ a b, 0 < o.R a b
  oi : i.Outward (core i.R i.z)
  oo : o.Outward (core o.R o.z)
  nest : closure (core i.R i.z) ⊆ core o.R o.z
  thin : ∀ x ∈ closure (core o.R o.z), Metric.infDist x mirrorAxis < 1
  dom : Stress.StackDomains i.R i.z o.R o.z U V D
  vi : VacuumField U i.X
  vg : VacuumField V i.Y
  same : o.X = i.Y
  vo : VacuumField D (l • o.Y)
  zero : poloidalPeriod (l • o.Y) o.R o.z 0 = 0
  ji : i.BaseJump l μ p q
  jo : o.BaseJump l μ q 0
  mark : ∃ (T : Map3) (ξ β : ℝ), Nonempty (MarkedSeed T (o.X ∘ T) ξ β) ∧
    Irrational ξ ∧ range o.toTestFace.map = range T

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
