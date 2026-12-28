/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeLimit

/-! # Actual signed production on each cross-section of the cone -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


def rate (D : Set Space) (b : ℝ) (S : ℝ → Space → ℝ) (t : ℝ) :=
  Cuts.mass (safe D b t) S t

theorem rate_measurable (D : Set Space) (b : ℝ) (m : Measurable (Function.uncurry S)) :
    StronglyMeasurable (rate D b S) := by
  have eq : rate D b S = fun t => ∫ x, (safe D b t).indicator (S t) x := by
    funext t
    rw [integral_indicator (safe_open D b t).measurableSet]
    rfl
  rw [eq]
  apply StronglyMeasurable.integral_prod_right
  have z := m.indicator (isOpen_lt (continuous_const (y:=(0:ℝ))) (continuous_margin D b)).measurableSet
  exact z.stronglyMeasurable

theorem rate_int (d : Regular D) (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    IntervalIntegrable (rate D b S) volume a b := by
  rw [intervalIntegrable_iff,uIoc_of_le hab]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (rate_measurable D b h.measurable).aestronglyMeasurable (volume.real D * M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have e := safe_sub D ht.2
  have f := d.bd.measure_lt_top (μ:=volume)
  have k := h.source t (Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self ht))
  have i := norm_integral_le_of_norm_le (integrableOn_const (C:=M)
    (measure_ne_top_of_subset e f.ne)) (ae_restrict_of_ae_restrict_of_subset (e.trans sub) k)
  rw [setIntegral_const,smul_eq_mul] at i
  exact i.trans (mul_le_mul_of_nonneg_right (measureReal_mono e f.ne) h.pos)

variable {w : ℕ → ℝ × Space → ℝ}

theorem Exhausts.rate_limit (v : Exhausts D a b w) (d : Regular D)
    (sub : D ⊆ W) (h : Balance W 10 M ρ S J)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    Tendsto (fun n => ∫ t in a..b, tested (w n) S t) atTop
      (𝓝 (∫ t in a..b, rate D b S t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => volume.real D * M)
    _ _ intervalIntegrable_const
  · filter_upwards with t ht
    rw [uIoc_of_le hab] at ht
    have j := Ioc_subset_Icc_self ht
    exact v.limit (ρ:=S) d j (h.measurable.comp (measurable_const.prodMk measurable_id))
      (ae_restrict_of_ae_restrict_of_subset sub (h.source _ (Icc_subset_Icc ha.1 hb.2 j)))
  · filter_upwards with n
    exact (intervalIntegrable_iff.mp
      (source_int d sub h (v.test n).regular.continuous (v.test n).inside ha hb hab)).aestronglyMeasurable
  filter_upwards with n
  filter_upwards with t ht
  rw [uIoc_of_le hab] at ht
  have j := Ioc_subset_Icc_self ht
  rw [tested,restrict_test ((v.test n).inside _ j),← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le (integrableOn_const (C:=M) (d.bd.measure_lt_top (μ:=volume)).ne)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (h.source _ (Icc_subset_Icc ha.1 hb.2 j))] with x hx
  rw [slice,norm_mul,Real.norm_of_nonneg (v.unit n (t,x)).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (v.unit _ _).2).trans hx

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
