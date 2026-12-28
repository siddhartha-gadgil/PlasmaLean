/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPopulation

/-! # A coupling with the full living population -/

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

abbrev Pair (S : Finset Space) := (ℝ × Route S) × Mark

def coupled (a : ∀ v : S, Segments D y i (g v) v δ) (P : Measure (Route S)) :=
  (Action.population P first last) ⊗ₘ kernel a

theorem Complete.finite_coupling (q : Complete h a P) : IsFiniteMeasure (coupled a P) := by
  let := q.finite_population
  unfold coupled
  infer_instance

theorem Complete.living (q : Complete h a P) :
    (coupled a P).fst = Action.population P first last := by
  let := q.finite_population
  ext U m
  rw [coupled,Measure.fst_apply m,Measure.compProd_apply (m.preimage measurable_fst)]
  refine Eq.trans ?_ (lintegral_indicator_one m)
  apply lintegral_congr_ae
  filter_upwards [q.probability] with p hp
  by_cases k : p ∈ U
  · have u : Prod.mk p ⁻¹' (Prod.fst ⁻¹' U) = (univ : Set Mark) := eq_univ_of_forall fun _ => k
    rw [u,hp,indicator_of_mem k]
    rfl
  have u : Prod.mk p ⁻¹' (Prod.fst ⁻¹' U) = (∅ : Set Mark) := eq_empty_of_forall_notMem fun _ => k
  rw [u,measure_empty,indicator_of_notMem k]

def discrepancy (p : Pair S) := ‖transportVelocity p.2 - pathSpeed trace p.1‖

theorem discrepancy_meas : Measurable (discrepancy (S:=S)) :=
  ((measurable_transportVelocity.comp measurable_snd).sub
    (trace_observable.joint.snd.comp measurable_fst)).norm

theorem Complete.accuracy (q : Complete h a P) :
    ∀ᵐ z ∂coupled a P, discrepancy z ≤ 2*δ := by
  let := q.finite
  let := q.finite_population
  have m := measurableSet_le (discrepancy_meas (S:=S)) (measurable_const (a:=2*δ))
  apply (Measure.ae_compProd_iff m).mpr
  have e : MeasurableSet {p : ℝ × Route S | ∀ᵐ r ∂kernel a p, discrepancy (p,r) ≤ 2*δ} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ:=kernel a) m.compl) measurable_const
  apply along_lives e
  filter_upwards [q.causal] with H j
  exact (j.1.kernel_read a).mono fun _ v => v.2.2

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
