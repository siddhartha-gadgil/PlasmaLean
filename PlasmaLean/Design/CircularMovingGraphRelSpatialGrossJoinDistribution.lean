/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTally

/-! # Exact spacetime velocity distribution after endpoint gluing -/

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

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}
variable {f : Event × Space → ℝ≥0∞}

def windowVelocities (a : Segments D y i w v δ) := velocities a.μ a.B a.E a.X

theorem velocity_sum (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (m : Measurable f) :
    (∫⁻ z, f z ∂velocities P first last trace) =
      ∑ v : S, ∫⁻ z, f z ∂windowVelocities (a v) := by
  rw [velocity_observable r j m,poolLaw,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro v _
  let := (a v).lift.paths.finite
  rw [lintegral_map (piece_meas.score_meas m) (encode_meas v),windowVelocities,
    (window_meas (a v)).test m]
  rfl

theorem velocity_distribution (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    velocities P first last trace = ∑ v : S, windowVelocities (a v) := by
  ext U m
  rw [sum_apply]
  have b : Measurable (U.indicator (1 : Event × Space → ℝ≥0∞)) := measurable_const.indicator m
  simpa only [lintegral_indicator_one m] using velocity_sum r j b

theorem transfer_test {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    {F : Event × Space → G} (m : Measurable F)
    (b : ∀ v : S, Integrable F (windowVelocities (a v))) :
    (∫ p, F (velocityAt trace p) ∂Action.population P first last) =
      ∑ v : S, ∫ p, F (velocityAt (a v).X p) ∂Action.population (a v).μ (a v).B (a v).E := by
  rw [← integral_map trace_observable.joint.aemeasurable m.aestronglyMeasurable,
    ← velocities,velocity_distribution r j,integral_finsetSum_measure (fun v _ => b v)]
  exact Finset.sum_congr rfl fun v _ =>
    integral_map (window_meas (a v)).joint.aemeasurable m.aestronglyMeasurable

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
