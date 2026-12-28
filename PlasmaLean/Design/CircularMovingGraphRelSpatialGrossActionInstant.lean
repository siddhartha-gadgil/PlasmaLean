/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionVelocities

/-! # The sharp quadratic action bound for instantaneous derivatives -/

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

theorem Data.instant (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (l : Sharp D ρ J μ X) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
      (∫ y, ‖deriv (X y) s‖^2 ∂μ) ≤ power D ρ J s := by
  have i := e.power_int (a:=0) (b:=10) Clock.launch.property Clock.finish.property
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (has_derivative h),ae_restrict_of_ae i.ae_hasDerivAt_integral]
    with s hs d j
  have p : s ∈ I := ⟨hs.1.le,hs.2.le⟩
  have u := j (Icc_subset_uIcc p) s (Icc_subset_uIcc p)
  apply le_of_tendsto_of_tendsto (average_speed_limit h d) u.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hs.2))] with r hr hu
  have m : 0 < r := hr
  have q : s+r ≤ 10 := by linarith only [show r < 10-s from hu]
  have k := l s p (s+r) ⟨p.1.trans (le_add_of_nonneg_right m.le),q⟩
    (le_add_of_nonneg_right m.le)
  rw [intervalIntegral.integral_same,sub_zero,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ m]
  simpa only [add_sub_cancel_left] using k

theorem derivative_square_int (h : SpatialLaw D ρ S μ B E X) :
    Integrable (fun p => ‖pathSpeed X p‖^2) (Current.slab μ 10) := by
  let := h.finite
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 10)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  unfold Current.slab
  apply (integrable_const (SI.light^2)).mono'
    ((velocity h).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Current.speed (h.motion p.2) p.1) 2

theorem Data.total_action (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (l : Sharp D ρ J μ X) :
    (∫ p, ‖pathSpeed X p‖^2 ∂Current.slab μ 10) ≤ ∫ s in 0..10, power D ρ J s := by
  let := h.finite
  have i := e.power_int (a:=0) (b:=10) Clock.launch.property Clock.finish.property
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10),
    Current.slab,integral_prod _ (derivative_square_int h)]
  exact integral_mono_ae (derivative_square_int h).integral_prod_left i.1 (e.instant h l)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
