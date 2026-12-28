/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTest
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinUniform

/-! # A common observed phase point and a single auxiliary uniform seed -/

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

abbrev Sample := Seed (Event × Mark)

def source (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  Join.uniform (phaseLaw D (cloud y i h))

def pinned (f : Sample → Route S) (p : Sample) : Pair S := ((p.1.1.1,f p),p.1.2)

theorem pinned_meas {f : Sample → Route S} (m : Measurable f) :
    Measurable (pinned f) :=
  (measurable_fst.fst.fst.prodMk m).prodMk measurable_fst.snd

structure Realizes (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) (f : Sample → Route S) : Prop where
  histories : Paired h a P
  joint : Measurable f
  draw : (source D y i h).map (pinned f) = coupled a P
  through : ∀ᵐ p ∂source D y i h, trace (f p) p.1.1.1 = p.1.1.2

theorem Paired.realize [Nonempty S] (q : Paired h a P) :
    ∃ f : Sample → Route S, Realizes h a P f := by
  let : StandardBorelSpace (Piece S) := StandardBorelSpace.prod
  let : StandardBorelSpace (Route S) := inferInstance
  let : StandardBorelSpace (ℝ × Route S) := StandardBorelSpace.prod
  let : StandardBorelSpace (Pair S) := StandardBorelSpace.prod
  let := q.finite_coupling
  obtain ⟨r,m,b,u⟩ := sample_above phasePoint_meas q.measured
  let f (z : Sample) := (r z).1.2
  refine ⟨f,q,m.fst.snd,?_,?_⟩
  · refine Eq.trans (Measure.map_congr ?_) b
    filter_upwards [u] with z w
    exact Prod.ext (Prod.ext (congrArg (fun p => p.1.1) w).symm rfl)
      (congrArg Prod.snd w).symm
  · filter_upwards [u] with z w
    have k : (r z).1.1 = z.1.1.1 := congrArg (fun p => p.1.1) w
    rw [← k]
    exact congrArg (fun p => p.1.2) w

variable {f : Sample → Route S}

theorem Realizes.finite_phase (q : Realizes h a P f) :
    IsFiniteMeasure (phaseLaw D (cloud y i h)) := by
  let := q.histories.finite_coupling
  rw [← q.histories.measured]
  infer_instance

theorem Realizes.finite (q : Realizes h a P f) : IsFiniteMeasure (source D y i h) := by
  let := q.finite_phase
  unfold source Join.uniform
  infer_instance

theorem Realizes.projects (q : Realizes h a P f) :
    (source D y i h).fst = phaseLaw D (cloud y i h) := by
  let := q.finite_phase
  exact uniform_first _

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
