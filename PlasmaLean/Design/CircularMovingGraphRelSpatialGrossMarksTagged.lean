/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksCap

/-! # Velocity moments and atomlessness of the capped mark law -/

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

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment


variable {R : ℝ} {f : PhaseMoment.Field ℝ}

theorem tagged_law (m : Major R f) (n : ∀ t x, ∀ᵐ p ∂cap R, 0 ≤ f t x p)
    (i : Fin 4) : Law (PhaseMoment.mean R f)
      (PhaseMoment.mean R (fun t x p => f t x p • SI.speed i p)) (tagged i R f) := by
  constructor
  · exact fun _ a => tagged_joint m i a
  · intro z
    let := cap_finite m z
    unfold tagged
    infer_instance
  · intro z
    have k := cap_test m n z (fun _ => (1:ℝ))
    rw [tagged,measureReal_def,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ]
    simpa only [PhaseMoment.mean,integral_const,smul_eq_mul,mul_one,measureReal_def] using k
  · intro z
    rw [tagged,integral_map measurable_prodMk_left.aemeasurable
      measurable_transportVelocity.aestronglyMeasurable]
    exact cap_test m n z _
  intro z v
  have a : MeasurableSet {m | transportVelocity m = v} :=
    measurableSet_eq_fun measurable_transportVelocity measurable_const
  rw [tagged,Measure.map_apply measurable_prodMk_left a]
  exact (withDensity_absolutelyContinuous _ _) (same_speed_null R i v)

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
