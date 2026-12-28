/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinKernel

/-! # Probability and conditional expectation on the living population -/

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

theorem along_lives [IsFiniteMeasure P] {R : ℝ × Route S → Prop}
    (m : MeasurableSet {p | R p})
    (q : ∀ᵐ H ∂P, ∀ᵐ t ∂volume.restrict (Icc (first H) (last H)), R (t,H)) :
    ∀ᵐ p ∂Action.population P first last, R p := by
  have l := living_measurable (first_meas (S:=S)) last_meas
  have w : MeasurableSet {p : ℝ × Route S | p ∈ living first last → R p} :=
    MeasurableSet.imp l m
  rw [Action.population,ae_restrict_iff' l,Current.slab,← Measure.prod_swap,
    ae_map_iff measurable_swap.aemeasurable w]
  apply (Measure.ae_prod_iff_ae_ae (w.preimage measurable_swap)).mpr
  filter_upwards [q] with H j
  exact ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp j)

theorem Complete.finite (q : Complete h a P) : IsFiniteMeasure P :=
  Joined.finite q.joined

theorem Complete.finite_population (q : Complete h a P) :
    IsFiniteMeasure (Action.population P first last) := by
  let := q.finite
  let := finite_slab (μ:=P)
  unfold Action.population
  infer_instance

theorem Complete.probability (q : Complete h a P) :
    ∀ᵐ p ∂Action.population P first last, kernel a p univ = 1 := by
  let := q.finite
  apply along_lives (measurableSet_eq_fun ((kernel a).measurable_coe MeasurableSet.univ)
    measurable_const)
  filter_upwards [q.causal] with H j
  exact (j.1.kernel_read a).mono fun _ v => v.1.measure_univ

theorem Complete.mean (q : Complete h a P) :
    ∀ᵐ p ∂Action.population P first last,
      (∫ m, transportVelocity m ∂kernel a p) = pathSpeed trace p := by
  let := q.finite
  have m : Measurable (fun p => ∫ z, transportVelocity z ∂kernel a p) :=
    (StronglyMeasurable.integral_kernel (κ:=kernel a)
      measurable_transportVelocity.stronglyMeasurable).measurable
  apply along_lives (measurableSet_eq_fun m trace_observable.joint.snd)
  filter_upwards [q.causal] with H j
  exact (j.1.kernel_read a).mono fun _ v => v.2.1

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
