/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRadii

/-! # A measurable lower radius for remaining in a single velocity window -/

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
variable {f : Frame → Route S}

def room (t : ℝ) (u : Piece S) :=
  min (if beginAt u = 0 then 1 else t - beginAt u)
    (if endAt u = 10 then 1 else endAt u - t)

def selected (t : ℝ) (H : Route S) := entry H (index (t,H))

def radius (t : ℝ) (H : Route S) := room t (selected t H)

theorem room_meas (t : ℝ) : Measurable (room (S:=S) t) :=
  (Measurable.ite (measurableSet_eq_fun begin_meas measurable_const) measurable_const
    (measurable_const.sub begin_meas)).min
      (Measurable.ite (measurableSet_eq_fun end_meas measurable_const) measurable_const
        (end_meas.sub measurable_const))

theorem radius_meas (t : ℝ) : Measurable (radius (S:=S) t) := by
  have m : Measurable (fun z : Route S × ℕ => entry z.1 z.2) :=
    measurable_from_prod_countable_left entry_meas
  exact (room_meas _).comp (m.comp (measurable_id.prodMk (index_meas.comp measurable_prodMk_left)))

theorem Valid.positive_radius (q : Valid D y i δ g H) (b : RegularAt H t)
    (l : Active H t n) : 0 < radius t H := by
  rw [radius,selected,q.index_eq b.free l,room]
  apply lt_min
  · split
    · exact zero_lt_one
    next k =>
      apply sub_pos.mpr
      refine l.2.1.lt_of_ne fun e => k (e.trans ?_)
      rw [q.begin l.1] at e
      cases n with
      | zero => exact b.first e
      | succ n => exact False.elim (b.free n l.1 e)
  split
  · exact zero_lt_one
  next k =>
    apply sub_pos.mpr
    refine l.2.2.lt_of_ne fun e => k (e.symm.trans ?_)
    rcases (Nat.succ_le_of_lt l.1).eq_or_lt with v|v
    · apply b.last
      rw [← q.complete,← v]
      exact e.symm
    exact False.elim (b.free n v e.symm)

theorem Valid.within (q : Valid D y i δ g H) (b : RegularAt H t) (l : Active H t n)
    {s : ℝ} (hs : s ∈ I) (k : |s-t| ≤ radius t H) : Active H s n := by
  rw [radius,selected,q.index_eq b.free l,room,le_min_iff] at k
  have e := abs_le.mp k.1
  have j := abs_le.mp k.2
  refine ⟨l.1,?_,?_⟩
  · split at e
    next p => rw [p]; exact hs.1
    linarith [e.1]
  split at j
  next p => rw [p]; exact hs.2
  linarith [j.2]

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
