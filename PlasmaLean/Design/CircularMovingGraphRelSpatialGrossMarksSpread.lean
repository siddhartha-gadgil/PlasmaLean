/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksObservation

/-! # The thermal mark velocity has strictly positive variance -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem Law.off_velocity (k : Law ρ J L) (z : ℝ × Space) (v : Space) :
    ∀ᵐ m ∂conditional L z, transportVelocity m ≠ v := by
  rw [ae_iff]
  simpa only [ne_eq,not_not] using k.not_single z v

theorem Law.spread_int (k : Law ρ J L) (p : 0 < ρ z.1 z.2) (v : Space) :
    Integrable (fun m => ‖transportVelocity m-v‖^2) (conditional L z) := by
  let := k.probability p
  have q : Measurable (fun m => ‖transportVelocity m-v‖^2) :=
    (measurable_transportVelocity.sub measurable_const).norm.pow_const 2
  refine (integrable_const ((SI.light+‖v‖)^2)).mono' q.aestronglyMeasurable ?_
  filter_upwards with m
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (speed_cap m) le_rfl)) _

theorem Law.spread (k : Law ρ J L) (p : 0 < ρ z.1 z.2) (v : Space) :
    0 < ∫ m, ‖transportVelocity m-v‖^2 ∂conditional L z := by
  let := k.probability p
  have n : ∀ᵐ m ∂conditional L z, 0 ≤ ‖transportVelocity m-v‖^2 :=
    ae_of_all _ fun _ => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) ?_
  intro a
  obtain ⟨m,u,b⟩ := ((k.off_velocity z v).and
    ((integral_eq_zero_iff_of_nonneg_ae n (k.spread_int p v)).mp a.symm)).exists
  exact u (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b)))

/-- A single-instant observation has the specified mean transport,
while its sampled velocities differ almost surely from that mean.
No independent sampling in continuous time is postulated. -/
structure ObservationAt (L : Cloud) (z : ℝ × Space) (v : Space) : Prop where
  probability : IsProbabilityMeasure (conditional L z)
  expected : (∫ m, transportVelocity m ∂conditional L z) = v
  distinct : ∀ᵐ m ∂conditional L z, transportVelocity m ≠ v
  spread : 0 < ∫ m, ‖transportVelocity m-v‖^2 ∂conditional L z

theorem Law.reading (k : Law ρ J L) (p : 0 < ρ z.1 z.2) :
    ObservationAt L z (bulk ρ J z) :=
  ⟨k.probability p,k.expected _,k.off_velocity _ _,k.spread p _⟩

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
