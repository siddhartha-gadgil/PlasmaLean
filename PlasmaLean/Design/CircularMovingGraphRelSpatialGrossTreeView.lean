/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCountable

/-! # Measurable marked observations on a time slice -/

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
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {A : Set ℝ} {U : Set (Space × Mark)}

def boxAt (A : Set ℝ) (U : Set (Space × Mark)) :=
  {z : Event × Mark | z.1.1 ∈ A ∧ (z.1.2,z.2) ∈ U}

theorem boxAt_meas (m : MeasurableSet A) (b : MeasurableSet U) :
    MeasurableSet (boxAt A U) :=
  (m.preimage measurable_fst.fst).inter
    (b.preimage (measurable_fst.snd.prodMk measurable_snd))

def atMark (i : Fin 4) (t : ℝ) (u : Tree.Path D) : Space × Mark :=
  (walk u t,i,momentum i u t)

theorem atMark_meas (i : Fin 4) (t : ℝ) : Measurable (atMark (D:=D) i t) :=
  ((marked_meas i).fst.snd.prodMk (marked_meas i).snd).comp measurable_prodMk_left

def view (R : Measure (Tree.Path D)) (i : Fin 4) (t : ℝ) :=
  (R.restrict (present birth death t)).map (atMark i t)

instance finite_view [IsFiniteMeasure R] : IsFiniteMeasure (view R i t) := by
  unfold view
  infer_instance

theorem view_apply (m : MeasurableSet U) :
    view R i t U =
      R {u | u ∈ present birth death t ∧ atMark i t u ∈ U} := by
  rw [view,Measure.map_apply (atMark_meas _ _) m,
    Measure.restrict_apply (m.preimage (atMark_meas _ _)),inter_comm]
  rfl

theorem view_meas [IsFiniteMeasure R] (m : MeasurableSet U) :
    Measurable (fun t => view R i t U) := by
  simp_rw [view_apply m]
  have b := living_measurable (observable (D:=D)).begins observable.ends
  have j : Measurable (fun z : ℝ × Tree.Path D => atMark i z.1 z.2) :=
    (marked_meas i).fst.snd.prodMk (marked_meas i).snd
  exact measurable_measure_prodMk_left (b.inter (m.preimage j))

theorem observed_apply {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {B : Cloud}
    (q : Law ρ J B) (m : MeasurableSet U) :
    observed D B t U = ∫⁻ x in D, B (t,x) (Prod.mk x ⁻¹' U) := by
  rw [Splice.observed,Measure.bind_apply m (sighting_meas q t).aemeasurable]
  simp only [sighting,Measure.map_apply measurable_prodMk_left m]

theorem observed_meas {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {B : Cloud}
    (q : Law ρ J B) (m : MeasurableSet U) :
    Measurable (fun t => observed D B t U) := by
  simp_rw [observed_apply q m]
  have b := q.joint _ (m.preimage (measurable_fst.snd.prodMk measurable_snd))
  exact Measurable.lintegral_prod_right
    (f:=fun (t : ℝ) (x : Space) => B (t,x) (Prod.mk x ⁻¹' U)) b

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
