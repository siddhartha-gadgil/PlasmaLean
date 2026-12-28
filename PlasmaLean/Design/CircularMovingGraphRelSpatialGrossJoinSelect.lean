/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinLimit

/-! # A measurable velocity label along assembled histories -/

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
variable {p : ℝ × Route S} {n : ℕ}

def found (n : ℕ) (p : ℝ × Route S) := Active p.2 p.1 n ∨ n = Join.length p.2

theorem found_meas (n : ℕ) : MeasurableSet {p : ℝ × Route S | found n p} := by
  have e : Measurable (fun p : ℝ × Route S => entry p.2 n) :=
    (entry_meas n).comp measurable_snd
  exact ((measurableSet_lt measurable_const (length_meas.comp measurable_snd)).inter
    ((measurableSet_le (begin_meas.comp e) measurable_fst).inter
      (measurableSet_le measurable_fst (end_meas.comp e)))).union
        (measurableSet_eq_fun measurable_const (length_meas.comp measurable_snd))

theorem has_index (p : ℝ × Route S) : ∃ n, found n p :=
  ⟨Join.length p.2,Or.inr rfl⟩

open Classical in
def index (p : ℝ × Route S) := Nat.find (has_index p)

theorem index_meas : Measurable (index (S:=S)) := by
  classical
  exact Measurable.find (f:=fun n _ => n) (fun _ => measurable_const) found_meas has_index

theorem Valid.index_eq (q : Valid D y i δ g H) (b : NoJoin H t) (k : Active H t n) :
    index (t,H) = n := by
  classical
  have d : found (index (t,H)) (t,H) := Nat.find_spec (has_index (t,H))
  rcases d with d|d
  · exact q.unique b d k
  have m : index (t,H) ≤ n := Nat.find_min' (has_index (t,H)) (Or.inl k)
  exact False.elim (k.1.not_ge (d ▸ m))

def label (p : ℝ × Route S) := (entry p.2 (index p)).1

theorem label_meas : Measurable (label (S:=S)) := by
  have m : Measurable (fun p : Route S × ℕ => (entry p.1 p.2).1) :=
    measurable_from_prod_countable_left fun n => (entry_meas n).fst
  exact m.comp (measurable_snd.prodMk index_meas)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
