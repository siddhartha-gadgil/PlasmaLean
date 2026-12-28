/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinDirection

/-! # Conditional sampling of full trajectories at every chosen time -/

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

abbrev Frame := Seed (Space × Mark)

def frame (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) (t : ℝ) :=
  Join.uniform (observed D (cloud y i h) t)

def picked (f : Frame → Route S) (z : Frame) := (f z,z.1.2)

structure Draws (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) (t : ℝ) (f : Frame → Route S) : Prop where
  histories : Paired h a P
  time : t ∈ I
  joint : Measurable f
  draw : (frame D y i h t).map (picked f) = snapshot a P t
  through : ∀ᵐ z ∂frame D y i h t, trace (f z) t = z.1.1

theorem Paired.draws [Nonempty S] (q : Paired h a P) (k : t ∈ I) :
    ∃ f : Frame → Route S, Draws h a P t f := by
  let : StandardBorelSpace (Piece S) := StandardBorelSpace.prod
  let : StandardBorelSpace (Route S) := inferInstance
  let : StandardBorelSpace (Route S × Mark) := StandardBorelSpace.prod
  let := q.finite_snapshot t
  obtain ⟨r,m,b,u⟩ := sample_above (placed_meas t) (q.placed k)
  refine ⟨fun z => (r z).1,q,k,m.fst,?_,?_⟩
  · refine Eq.trans (Measure.map_congr ?_) b
    filter_upwards [u] with z w
    exact Prod.ext rfl (congrArg Prod.snd w).symm
  exact u.mono fun _ w => congrArg Prod.fst w

variable {f : Frame → Route S}

theorem Draws.finite_observed (u : Draws h a P t f) :
    IsFiniteMeasure (observed D (cloud y i h) t) := by
  let := u.histories.finite_snapshot t
  rw [← u.histories.placed u.time]
  infer_instance

theorem Draws.finite (u : Draws h a P t f) : IsFiniteMeasure (frame D y i h t) := by
  let := u.finite_observed
  unfold frame Join.uniform
  infer_instance

theorem Draws.projects (u : Draws h a P t f) :
    (frame D y i h t).fst = observed D (cloud y i h) t := by
  let := u.finite_observed
  exact uniform_first _

theorem Draws.living (u : Draws h a P t f) :
    (frame D y i h t).map f = liveAt P t := by
  rw [← u.histories.snapshot_fst u.time,← u.draw]
  exact (Measure.fst_map_prodMk u.joint measurable_fst.snd).symm

theorem Draws.local (u : Draws h a P t f) :
    ∀ᵐ z ∂frame D y i h t, LocalMotion D δ t (f z) z.1.2 := by
  have b := u.histories.localMotion u.time
  rw [← u.draw] at b
  exact ae_of_ae_map (u.joint.prodMk measurable_fst.snd).aemeasurable b

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
