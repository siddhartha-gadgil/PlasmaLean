/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinCausal

/-! # The live velocity condition is Borel on segment space -/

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

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

theorem ae_meas {R : Piece S → ℝ → Prop}
    (m : MeasurableSet {p : Piece S × ℝ | R p.1 p.2}) :
    MeasurableSet {u : Piece S | ∀ᵐ t ∂volume.restrict (Icc (beginAt u) (endAt u)), R u t} := by
  let A := {p : Piece S × ℝ | p.2 ∈ Icc (beginAt p.1) (endAt p.1) ∧ ¬ R p.1 p.2}
  have n : MeasurableSet A :=
    ((measurableSet_le (begin_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (end_meas.comp measurable_fst))).inter m.compl
  have q : Measurable (fun u => volume (Prod.mk u ⁻¹' A)) := measurable_measure_prodMk_left n
  suffices {u : Piece S | ∀ᵐ t ∂volume.restrict (Icc (beginAt u) (endAt u)), R u t} =
      {u | volume (Prod.mk u ⁻¹' A) = 0} by
    rw [this]
    exact measurableSet_eq_fun q measurable_const
  ext u
  simp only [mem_ofPred_eq,ae_restrict_iff' measurableSet_Icc,ae_iff,not_imp]
  rfl

def prescribed (y : SI.System W) (i : Fin 4) (w : Space → ℝ) (u : Piece S) :=
  ∀ᵐ t ∂volume.restrict (Icc (beginAt u) (endAt u)),
    0 < (y.u i).moment w t (path u t) ∧
      deriv (path u) t = bulk ((y.u i).moment w) (Windows.flow y i w) (t,path u t)

theorem prescribed_meas (y : SI.System W) (i : Fin 4) (d : ContDiff ℝ ∞ w) :
    MeasurableSet {u : Piece S | prescribed y i w u} := by
  have b : Measurable (bulk ((y.u i).moment w) (Windows.flow y i w)) :=
    ((y.u i).parts d).meas_mean.inv.smul ((y.u i).flows d).meas_mean
  have x : Continuous (fun p : Piece S × ℝ => path p.1 p.2) :=
    eval_cont.comp continuous_swap
  have z : Measurable (fun p : Piece S × ℝ => (p.2,path p.1 p.2)) :=
    measurable_snd.prodMk x.measurable
  apply ae_meas
  exact (measurableSet_lt measurable_const (((y.u i).parts d).meas_mean.comp z)).inter
    (measurableSet_eq_fun (measurable_deriv_with_param (f:=fun u => path u) x) (b.comp z))

theorem pool_prescribed (r : Windows.Resolved D y i δ S h g a) :
    ∀ᵐ u ∂poolLaw a, prescribed y i (g u.1) u := by
  have m : MeasurableSet {u : Piece S | ∀ v : S, u.1 = v → prescribed y i (g v) u} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun v => (measurableSet_eq_fun measurable_fst measurable_const).imp
      (prescribed_meas y i (r.partition.smooth v v.property))
  refine (pool_ae (a:=a) m ?_).mono fun u q => q u.1 rfl
  intro v
  filter_upwards [(a v).lift.observations] with z hz
  intro j hj
  rw [← hj]
  exact hz.1.follows.mono fun _ p => ⟨p.1,p.2.deriv⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
