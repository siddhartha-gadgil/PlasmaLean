/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTimed

/-! # Actual sampling intervals at every instant including the two ends -/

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
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Frame → Route (T j)}
variable {t : ℝ} {r : ℕ → ℝ}

theorem forward_spans (k : t ∈ I) (l : t < 10) (e : ∀ j, 0 < r j) :
    Spans t r (fun _ => t) (fun j => t + min (r j) (10-t)) := by
  intro j
  have v := lt_min (e j) (sub_pos.mpr l)
  have b := min_le_right (r j) (10-t)
  refine ⟨k,by simpa using (e j).le,⟨k.1.trans (le_add_of_nonneg_right v.le),?_⟩,?_,
    lt_add_of_pos_right t v⟩
  · linarith
  rw [add_sub_cancel_left,abs_of_pos v]
  exact min_le_left _ _

theorem backward_spans (k : t ∈ I) (l : 0 < t) (e : ∀ j, 0 < r j) :
    Spans t r (fun j => t - min (r j) t) (fun _ => t) := by
  intro j
  have v := lt_min (e j) l
  refine ⟨⟨sub_nonneg.mpr (min_le_right _ _),(sub_le_self t v.le).trans k.2⟩,?_,k,
    by simpa using (e j).le,sub_lt_self t v⟩
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos v]
  exact min_le_left _ _

theorem Timed.spans (w : Timed h a P t f r) : ∃ s u, Spans t r s u := by
  have k := (w.laws 0).time
  rcases k.2.eq_or_lt with l|l
  · exact ⟨_,_,backward_spans k (by rw [l]; norm_num) w.positive⟩
  exact ⟨_,_,forward_spans k l w.positive⟩

variable {S : Finset Space}

def chordPoint (t s u : ℝ) (H : Route S) := (trace H t,chord H s u)

theorem chordPoint_meas (t s u : ℝ) : Measurable (chordPoint (S:=S) t s u) := by
  have e (x : ℝ) : Measurable (fun H : Route S => trace H x) :=
    trace_meas.comp (measurable_const.prodMk measurable_id)
  exact (e t).prodMk ((measurable_const (a:=(u-s)⁻¹)).smul ((e u).sub (e s)))

def chordLaw (P : Measure (Route S)) (t s u : ℝ) :=
  (liveAt P t).map (chordPoint t s u)

def physical (z : Space × Mark) := (z.1,transportVelocity z.2)

theorem physical_meas : Measurable physical :=
  measurable_fst.prodMk (measurable_transportVelocity.comp measurable_snd)

def velocityLaw (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) (t : ℝ) :=
  (observed D (cloud y i h) t).map physical

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
