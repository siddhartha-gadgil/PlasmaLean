/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinConverges

/-! # Sampling the marked population at a prescribed instant -/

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

def liveAt (P : Measure (Route S)) (t : ℝ) := P.restrict (present first last t)

def fixedKernel (a : ∀ v : S, Segments D y i (g v) v δ) (t : ℝ) :=
  (kernel a).comap (Prod.mk t) measurable_prodMk_left

instance finite_fixedKernel : ProbabilityTheory.IsFiniteKernel (fixedKernel a t) := by
  unfold fixedKernel
  infer_instance

def snapshot (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) (t : ℝ) := liveAt P t ⊗ₘ fixedKernel a t

def placed (t : ℝ) (z : Route S × Mark) := (trace z.1 t,z.2)

theorem placed_meas (t : ℝ) : Measurable (placed (S:=S) t) :=
  (trace_meas.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd

def sighting (L : Cloud) (t : ℝ) (x : Space) := (L (t,x)).map (Prod.mk x)

def observed (D : Set Space) (L : Cloud) (t : ℝ) :=
  (volume.restrict D).bind (sighting L t)

theorem sighting_meas {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud}
    (k : Law ρ J L) (t : ℝ) : Measurable (sighting L t) := by
  apply Measure.measurable_of_measurable_coe
  intro U m
  simp only [sighting,Measure.map_apply measurable_prodMk_left m]
  exact (k.joint _ (m.preimage (measurable_fst.snd.prodMk measurable_snd))).comp
    measurable_prodMk_left

theorem Complete.finite_live (q : Complete h a P) (t : ℝ) : IsFiniteMeasure (liveAt P t) := by
  let := q.finite
  unfold liveAt
  infer_instance

theorem Complete.finite_snapshot (q : Complete h a P) (t : ℝ) :
    IsFiniteMeasure (snapshot a P t) := by
  let := q.finite_live t
  unfold snapshot
  infer_instance

theorem Complete.placed (q : Complete h a P) (k : t ∈ I) :
    (snapshot a P t).map (Splice.placed t) = observed D (cloud y i h) t := by
  let := q.finite_live t
  ext U m
  rw [snapshot,Measure.map_apply (placed_meas _) m,
    Measure.compProd_apply (m.preimage (placed_meas _)),observed,
    Measure.bind_apply m (sighting_meas q.marked_law t).aemeasurable]
  simp only [sighting,Measure.map_apply measurable_prodMk_left m]
  exact q.fixed k m

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
