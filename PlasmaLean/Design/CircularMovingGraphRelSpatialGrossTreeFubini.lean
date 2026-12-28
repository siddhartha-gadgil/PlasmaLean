/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreePopulation

/-! # Integrating along the active parts of every trajectory -/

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
variable {F : Probe} {s r : ℝ}

theorem active_integral {f : ℝ → ℝ}
    (q : Trajectory D (beginAt u) (endAt u) (path u)) :
    (∫ t in Ioc (0:ℝ) 10, (Icc (beginAt u) (endAt u)).indicator f t) =
      ∫ t in beginAt u..endAt u, f t := by
  rw [integral_indicator measurableSet_Icc,Measure.restrict_congr_set
    (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10)),Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc q.first.1 q.last.2),
    intervalIntegral.integral_of_le q.order,Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem active_fubini [IsFiniteMeasure μ]
    (p : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u))
    {f : ℝ × Code → ℝ} (m : Measurable f) {B : ℝ} (k : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, f z ∂roots μ) = ∫ u, (∫ t in beginAt u..endAt u, f (t,u)) ∂μ := by
  let := finite_slab (μ:=μ)
  have i : Integrable f (Current.slab μ 10) :=
    Integrable.of_bound m.aestronglyMeasurable B (ae_of_all _ k)
  have b := living_measurable (begin_meas (S:=token)) end_meas
  rw [roots,Action.population,← integral_indicator b,Current.slab,integral_prod_symm _ (i.indicator b)]
  apply integral_congr_ae
  filter_upwards [p] with u w
  refine Eq.trans ?_ (active_integral (f:=fun t => f (t,u)) w)
  apply integral_congr_ae
  filter_upwards with t
  by_cases e : (t,u) ∈ living beginAt endAt
  · rw [indicator_of_mem e,indicator_of_mem (show t ∈ Icc (beginAt u) (endAt u) from e)]
  rw [indicator_of_notMem e,indicator_of_notMem (show t ∉ Icc (beginAt u) (endAt u) from e)]

theorem Basic.finite_phase (q : Basic D y i h μ) :
    IsFiniteMeasure (phaseLaw D (cloud y i h)) := by
  let := q.finite_roots
  constructor
  have e := congrArg (fun b : Measure Event => b univ) q.phase_site
  simp only [Measure.fst_apply MeasurableSet.univ,Measure.map_apply site_meas MeasurableSet.univ,
    preimage_univ] at e
  rw [e]
  exact measure_lt_top _ _

theorem Basic.frozen (q : Basic D y i h μ) (F : Probe) (v : Space) :
    (∫ u, Tree.frozen F v u ∂μ) =
      ∫ z, F.test (z.1,v) ∂phaseLaw D (cloud y i h) := by
  let := q.finite
  let f (x : Event) := F.test (x,v)
  have m : Measurable f := F.continuous.measurable.comp (measurable_id.prodMk measurable_const)
  have z := q.phase_site
  rw [Measure.fst] at z
  have b := congrArg (fun n : Measure Event => ∫ x, f x ∂n) z
  simp only [integral_map measurable_fst.aemeasurable m.aestronglyMeasurable,
    integral_map site_meas.aemeasurable m.aestronglyMeasurable] at b
  have e := active_fubini q.paths (m.comp site_meas) (B:=F.bound) (fun _ => F.bounded _)
  exact e.symm.trans b.symm

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
