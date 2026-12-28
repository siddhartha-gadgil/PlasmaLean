/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSnapshot

/-! # The marked snapshot has the entire living population as its first marginal -/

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

theorem snapshot_le [IsFiniteMeasure P] :
    (snapshot a P t).fst ≤ liveAt P t := by
  have : IsFiniteMeasure (liveAt P t) := by unfold liveAt; infer_instance
  apply Measure.le_iff.mpr
  intro A m
  rw [Measure.fst_apply m,snapshot,Measure.compProd_apply (m.preimage measurable_fst)]
  refine le_trans ?_ (lintegral_indicator_one m).le
  apply lintegral_mono
  intro H
  simp only
  by_cases b : H ∈ A
  · have u : Prod.mk H ⁻¹' (Prod.fst ⁻¹' A) = (univ : Set Mark) := eq_univ_of_forall fun _ => b
    rw [u,indicator_of_mem b]
    change conditional (cloud y i (g (label (t,H)))) (t,trace H t) univ ≤ 1
    rw [conditional,smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  have u : Prod.mk H ⁻¹' (Prod.fst ⁻¹' A) = (∅ : Set Mark) :=
    eq_empty_of_forall_notMem fun _ => b
  rw [u,measure_empty,indicator_of_notMem b]

theorem Complete.observed_mass (q : Complete h a P) (k : t ∈ I) :
    observed D (cloud y i h) t univ = liveAt P t univ := by
  have b : occupied S t univ = present first last t := by
    ext H
    simp [occupied,present]
  rw [liveAt,Measure.restrict_apply_univ,← b,q.stock _ k _ MeasurableSet.univ,
    Clock.stock,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,observed,
    Measure.bind_apply MeasurableSet.univ (sighting_meas q.marked_law t).aemeasurable]
  simp only [sighting,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ]
  exact lintegral_congr fun x => (q.marked_law.real_mass (t,x)).symm

theorem Complete.snapshot_fst (q : Complete h a P) (k : t ∈ I) :
    (snapshot a P t).fst = liveAt P t := by
  let := q.finite
  let := q.finite_snapshot t
  apply Measure.eq_of_le_of_measure_univ_eq snapshot_le
  rw [← q.observed_mass k,← q.placed k,Measure.fst_apply MeasurableSet.univ,
    Measure.map_apply (placed_meas _) MeasurableSet.univ,preimage_univ,preimage_univ]

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
