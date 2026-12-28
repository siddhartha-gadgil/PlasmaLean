/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeDifferential

/-! # Exact microscopic velocity tests on one limiting law of whole paths -/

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
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

variable [L.NeBot]

theorem Sequence.bound (p : Sequence a D y i h N L Q) (F : Probe) (k : ℕ) :
    ‖(∫ z, F.test z ∂full Q) - target F D y i h‖ ≤
      2 * F.scale * a.radius k * occupancy D y i h := by
  have v : Tendsto
      (fun n => 2*F.scale*a.radius k*occupancy D y i h +
        2 * F.bound * stepSize n * budget a D y i k 0 h) atTop
      (𝓝 (2 * F.scale * a.radius k * occupancy D y i h)) := by
    simpa using ((stepSize_limit.const_mul (2 * F.bound)).mul_const
      (budget a D y i k 0 h)).const_add (2 * F.scale * a.radius k * occupancy D y i h)
  exact le_of_tendsto_of_tendsto ((differentiate p.causal F).sub_const _).norm v
    (Eventually.of_forall fun n => p.all k F (stepSize n) (stepSize_pos n))

theorem Sequence.identity (p : Sequence a D y i h N L Q) (F : Probe) :
    (∫ z, F.test z ∂full Q) = target F D y i h := by
  have w : Tendsto (fun k => 2 * F.scale * a.radius k * occupancy D y i h) atTop (𝓝 0) := by
    simpa using (a.shrinks.const_mul (2 * F.scale)).mul_const (occupancy D y i h)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto w (Eventually.of_forall (p.bound F))))

theorem Sequence.probe (p : Sequence a D y i h N L Q) (F : Probe) :
    (∫ z, F.test z ∂full Q) = ∫ z, F.test z ∂measuredVelocities D y i h := by
  rw [p.identity,measuredVelocities,integral_map actual_meas.aemeasurable
    F.continuous.measurable.aestronglyMeasurable]
  rfl

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
