/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinActive

/-! # Pinned trajectories and their two observed velocity laws -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}
variable {f : Sample → Route S}

/-- A trajectory passes through the observed point and has an ordinary
derivative at the marked instant, with controlled error. -/
structure Pinned (D : Set Space) (δ : ℝ) (z : Sample) (H : Route S) : Prop where
  history : Trajectory D (first H) (last H) (trace H)
  alive : z.1.1.1 ∈ Ioo (first H) (last H)
  site : trace H z.1.1.1 = z.1.1.2
  derivative : DifferentiableAt ℝ (trace H) z.1.1.1
  nearby : ‖transportVelocity z.1.2 - deriv (trace H) z.1.1.1‖ ≤ 2*δ

theorem Realizes.pinned (q : Realizes h a P f) :
    ∀ᵐ z ∂source D y i h, Pinned D δ z (f z) := by
  have k := q.histories.accuracy
  rw [← q.draw] at k
  filter_upwards [q.pull q.histories.follow,q.pull q.histories.instant,q.through,
    q.pull q.histories.differentiable,ae_of_ae_map (pinned_meas q.joint).aemeasurable k]
    with z b w u c e
  exact ⟨b.2,w,u,c,e⟩

def derivativePoint (f : Sample → Route S) (z : Sample) := (z.1.1,atVelocity f z)

theorem Realizes.derivative_meas (q : Realizes h a P f) :
    Measurable (derivativePoint f) := measurable_fst.fst.prodMk q.velocity_meas

theorem Realizes.derivative_law (q : Realizes h a P f) :
    (source D y i h).map (derivativePoint f) = velocities P first last trace := by
  rw [velocities,← q.active,Measure.map_map trace_observable.joint q.active_meas]
  apply Measure.map_congr
  filter_upwards [q.through] with z w
  exact Prod.ext (Prod.ext rfl w.symm) rfl

theorem Realizes.actual_law (q : Realizes h a P f) :
    (source D y i h).map (actual ∘ Prod.fst) = measuredVelocities D y i h := by
  rw [measuredVelocities,← q.projects,Measure.fst,Measure.map_map actual_meas measurable_fst]

theorem Realizes.comparison_law (q : Realizes h a P f) :
    (source D y i h).map (fun z => (derivativePoint f z,z.1)) = comparison a P := by
  rw [comparison,← q.draw,Measure.map_map compareAt_meas (pinned_meas q.joint)]
  apply Measure.map_congr
  filter_upwards [q.through] with z w
  have k : z.1.1 = (z.1.1.1,trace (f z) z.1.1.1) := Prod.ext rfl w.symm
  exact Prod.ext (Prod.ext k rfl) (Prod.ext k rfl)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
