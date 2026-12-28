/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionWork

/-! # The bulk kinetic integral on the living population -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

theorem Data.bulk_square_int (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X) :
    Integrable (fun p => ‖bulk ρ J (observedAt X p)‖^2) (population μ B E) := by
  let := finite_population h
  apply (integrable_const (SI.light^2)).mono'
    ((e.bulk_meas.comp (observedAt_meas h)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [e.bulk_bound h] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hp _

theorem Data.bulk_square (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X) :
    (∫ p, ‖bulk ρ J (observedAt X p)‖^2 ∂population μ B E) =
      ∫ t in 0..10, power D ρ J t := by
  let := h.finite
  let f (p : ℝ × Y) := ‖bulk ρ J (observedAt X p)‖^2
  have l := living_measurable h.birth h.stop
  have i : Integrable ((living B E).indicator f) (Current.slab μ 10) :=
    (integrable_indicator_iff l).mpr (e.bulk_square_int h)
  rw [population,← integral_indicator l,Current.slab,integral_prod _ i,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let g (x : Space) := ‖bulk ρ J (t,x)‖^2
  have m : Measurable g := ((e.bulk_meas.comp
    (measurable_const.prodMk measurable_id)).norm.pow_const 2)
  have k (y) : (living B E).indicator f (t,y) =
      (present B E t).indicator (fun y => g (X y t)) y :=
    (indicator_comp_right (fun y => (t,y))).symm
  change (∫ y, (living B E).indicator f (t,y) ∂μ) = _
  simp_rw [k]
  rw [integral_indicator (present_meas h t)]
  exact e.integrate_occupants h ⟨ht.1.le,ht.2⟩ m

theorem live_bound (h : SpatialLaw D ρ S μ B E X) :
    (∫ p, ‖pathSpeed X p‖^2 ∂population μ B E) =
      ∫ p, ‖pathSpeed X p‖^2 ∂Current.slab μ 10 := by
  rw [population,← integral_indicator (living_measurable h.birth h.stop)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases q : p ∈ living B E
  · exact indicator_of_mem q _
  rw [indicator_of_notMem q,pathSpeed,inactive (h.motion p.2) q,norm_zero]
  norm_num

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
