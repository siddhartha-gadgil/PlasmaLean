/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeAligned

/-! # Every smooth nonnegative weight supplies a terminal law -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

theorem leaf (l : Enclosed D y i) (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ μ, Basic D y i h μ := by
  obtain ⟨_,_,e⟩ := l.data m b
  obtain ⟨Y,mY,M,B,E,X,q⟩ := (weighted_law y i m b).lift e
  let := q.paths.finite
  let f (z : Y) : Code := (tag,B z,E z,⟨X z,(q.paths.motion z).continuous⟩)
  have k : Measurable f := by
    apply measurable_const.prodMk
    apply q.paths.birth.prodMk
    apply q.paths.stop.prodMk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact q.paths.joint.comp (measurable_const.prodMk measurable_id)
  refine ⟨M.map f,inferInstance,m,b,?_,?_,?_,?_,?_,?_⟩
  · rw [Measure.map_map left_meas k]
    exact q.paths.starts
  · rw [Measure.map_map right_meas k]
    exact q.paths.ends
  · have j : ∀ᵐ u ∂M.map f, Splice.causal D u :=
      (ae_map_iff k.aemeasurable Splice.causal_closed.measurableSet).mpr
        (ae_of_all _ fun z => Splice.causal_iff.mpr (q.paths.motion z))
    exact j.mono fun _ u => Splice.causal_iff.mp u
  · apply (ae_map_iff k.aemeasurable (measurableSet_lt begin_meas end_meas)).mpr
    exact q.observations.mono fun _ u => u.1.strict
  · intro t ht A j
    rw [Measure.map_apply k (sight_meas _ _ j)]
    exact q.paths.active t ht A j
  intro v δ z
  apply (ae_map_iff k.aemeasurable (aligned_meas _ _)).mpr
  filter_upwards [q.observations] with a w
  exact w.2.mono fun _ j => z.expected y m j

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
