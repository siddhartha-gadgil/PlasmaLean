/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionOccupants

/-! # Expected active-clock increment equals the integrated live mass -/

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

theorem progress_integrable (h : SpatialLaw D ρ S μ B E X) (st : s ≤ t) :
    Integrable (progress B E s t) μ := by
  let := h.finite
  have q : Measurable (progress B E s t) :=
    (h.stop.min (h.birth.max measurable_const)).sub (h.stop.min (h.birth.max measurable_const))
  apply (integrable_const (t-s)).mono' q.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (show 0 ≤ progress B E s t y from sub_nonneg.mpr
    (middle_mono _ _ st))]
  exact middle_step _ _ st

theorem Data.progress (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t) :
    (∫ y, Action.progress B E s t y ∂μ) = ∫ u in s..t, (∫ x in D, ρ u x) := by
  let := h.finite
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let f := (living B E).indicator (fun _ => (1:ℝ))
  have i : Integrable f ((volume.restrict (Ioc s t)).prod μ) :=
    (integrable_const _).indicator (living_measurable h.birth h.stop)
  have j (y : Y) : (∫ u in Ioc s t, f (u,y)) = Action.progress B E s t y := by
    have k (u : ℝ) : f (u,y) = (Icc (B y) (E y)).indicator (fun _ => (1:ℝ)) u :=
      (indicator_comp_right (fun u => (u,y))).symm
    simp_rw [k]
    exact segment st
  rw [intervalIntegral.integral_of_le st]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => (j y).symm)) ?_
  rw [← integral_prod_symm f i,integral_prod f i]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have p := e.integrate_occupants h (Icc_subset_Icc hs.1 ht.2 (Ioc_subset_Icc_self hu))
    (g:=fun _ => (1:ℝ)) measurable_const
  have k (y : Y) : f (u,y) = (present B E u).indicator (fun _ => (1:ℝ)) y :=
    (indicator_comp_right (fun y => (u,y))).symm
  simp_rw [k]
  rw [integral_indicator (present_meas h u)]
  simpa only [one_mul] using p

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
