/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingBridge

/-! # Constructing a bridge from the physical conditional laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {K L : Kernel State State}

/-- Freezing dormant states preserves conditional balance on the expanded
population while making the output of a step the input of the next. -/
theorem Conditional.bridge (p : Conditional D y i r s K L) (j : r ∈ I) (k : s ∈ I) :
    Bridge D y i r s (onWindow r s K Kernel.id) (onWindow r s L 0) := by
  have := p.endpoint
  have := p.occupation
  obtain ⟨a,b⟩ := p.extended j k
  have c := incoming_inside p.regular y i p.ordered
  have e := passive_outside p.regular y i r s
  have v := snapshot_start p.regular y i k p.ordered
  refine ⟨p.regular,j,k,p.ordered,inferInstance,inferInstance,?_,a,b,?_,?_,p.equation.regular,?_⟩
  · intro x
    by_cases m : x.1 ∈ Icc r s
    · rw [onWindow_in _ _ m]
      exact p.bound _
    rw [onWindow_out _ _ m]
    simp
  · rw [v,ae_add_measure_iff]
    constructor
    · filter_upwards [p.support] with x h
      rw [onWindow_in _ _ h.1.1]
      exact h.2.1.mono fun z w => ⟨w.2,.inr ⟨h.1.1,w.1.1⟩⟩
    filter_upwards [e] with x h
    rw [onWindow_out _ _ h,Kernel.id_apply]
    simp [feasible,causal]
  · rw [v,ae_add_measure_iff]
    constructor
    · filter_upwards [p.time_windows,c] with x h m
      rw [onWindow_in _ _ m.1,onWindow_in _ _ m.1]
      exact h
    filter_upwards [e] with x h
    intro U _
    rw [onWindow_out _ _ h,onWindow_out _ _ h,Kernel.id_apply]
    simp
  intro u h
  rw [v,ae_add_measure_iff]
  constructor
  · filter_upwards [p.dynkin h,c] with x f m
    rw [onWindow_in _ _ m.1,onWindow_in _ _ m.1]
    exact f
  filter_upwards [e] with x m
  rw [onWindow_out _ _ m,onWindow_out _ _ m,Kernel.id_apply]
  simp [integrable_dirac]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
