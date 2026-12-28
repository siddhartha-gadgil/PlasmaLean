/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSource

/-! # A sampled living history is genuinely differentiable at the pinned instant -/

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
variable {f : Sample → Route S}

theorem Complete.instant (q : Complete h a P) :
    ∀ᵐ p ∂Action.population P first last, p.1 ∈ Ioo (first p.2) (last p.2) := by
  let := q.finite
  apply along_lives ((measurableSet_lt (first_meas.comp measurable_snd) measurable_fst).inter
    (measurableSet_lt measurable_fst (last_meas.comp measurable_snd)))
  exact ae_of_all _ fun H => by
    have k (z : ℝ) : ∀ᵐ t ∂volume, z ≠ t := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (k (first H)),
      ae_restrict_of_ae (k (last H))] with t l u v
    exact ⟨l.1.lt_of_ne u,l.2.lt_of_ne v.symm⟩

theorem Complete.differentiable (q : Complete h a P) :
    ∀ᵐ p ∂Action.population P first last, DifferentiableAt ℝ (trace p.2) p.1 := by
  let := q.finite
  let f (H : Route S) : C(ℝ,Space) := ⟨trace H,prefix_continuous H _⟩
  have m : Measurable f := ContinuousMap.measurable_iff_eval.mpr
    (fun _ => trace_meas.comp (measurable_const.prodMk measurable_id))
  have c : Continuous (Function.uncurry (fun z : C(ℝ,Space) => (z : ℝ → Space))) :=
    continuous_eval
  apply along_lives ((measurableSet_of_differentiableAt_with_param ℝ c).preimage
    ((m.comp measurable_snd).prodMk measurable_fst))
  filter_upwards [q.readings] with H j
  filter_upwards [j] with t k
  obtain ⟨_,v,_⟩ := k
  exact v.drift.differentiableAt

theorem Complete.follow (q : Complete h a P) :
    ∀ᵐ p ∂Action.population P first last,
    Valid D y i δ g p.2 ∧ Trajectory D (first p.2) (last p.2) (trace p.2) := by
  apply ae_restrict_of_ae
  have w : ∀ᵐ H ∂P, Valid D y i δ g H ∧ Trajectory D (first H) (last H) (trace H) :=
    q.causal.mono fun _ j => ⟨j.1,j.2.2⟩
  exact Measure.quasiMeasurePreserving_snd.ae w

def atInstant (f : Sample → Route S) (z : Sample) := (z.1.1.1,f z)

def atVelocity (f : Sample → Route S) (z : Sample) := deriv (trace (f z)) z.1.1.1

theorem Realizes.active (q : Realizes h a P f) :
    (source D y i h).map (atInstant f) = Action.population P first last := by
  rw [← q.histories.population,← q.draw,Measure.fst,
    Measure.map_map measurable_fst (pinned_meas q.joint)]
  rfl

theorem Realizes.active_meas (q : Realizes h a P f) : Measurable (atInstant f) :=
  measurable_fst.fst.fst.prodMk q.joint

theorem Realizes.velocity_meas (q : Realizes h a P f) : Measurable (atVelocity f) :=
  trace_observable.joint.snd.comp q.active_meas

theorem Realizes.pull (q : Realizes h a P f) {R : ℝ × Route S → Prop}
    (m : ∀ᵐ p ∂Action.population P first last, R p) :
    ∀ᵐ z ∂source D y i h, R (atInstant f z) := by
  rw [← q.active] at m
  exact ae_of_ae_map q.active_meas.aemeasurable m

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
