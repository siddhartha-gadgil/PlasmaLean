/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinAppend

/-! # One causal spatial trajectory for each finite joined history -/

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

def prefixPath (H : Route S) : ℕ → ℝ → Space
  | 0 => fun _ => (origin H).2
  | n+1 => append (prefixPath H n) (path (entry H n)) (beginAt (entry H n))

def trace (H : Route S) := prefixPath H (Join.length H)

structure Prefix (D : Set Space) (H : Route S) (n : ℕ) : Prop where
  motion : Trajectory D (first H) (instant H n) (prefixPath H n)
  finish : prefixPath H n (instant H n) = (anchor right H n).2
  agrees : ∀ j < n, ∀ t ∈ Icc (beginAt (entry H j)) (endAt (entry H j)),
    prefixPath H n t = path (entry H j) t

theorem Valid.prefixPath (q : Valid D y i δ g H) {n : ℕ} (l : n ≤ Join.length H) :
    Prefix D H n := by
  induction n with
  | zero =>
    have h := (q.pieces 0 q.positive).motion
    have z : first H ∈ I := (show beginAt (entry H 0) = first H from q.begin q.positive) ▸ h.first
    have b : (origin H).2 ∈ closure D := by
      rw [← q.initial]
      exact h.stays _
    refine ⟨⟨z,z,le_rfl,fun _ => b,?_,fun _ _ => rfl,fun _ _ => rfl⟩,rfl,
      fun _ a => False.elim (Nat.not_lt_zero _ a)⟩
    intro s t st
    rw [Splice.prefixPath,dist_self]
    exact mul_nonneg light_pos.le (sub_nonneg.mpr st)
  | succ n ih =>
    have p := ih (Nat.le_of_succ_le l)
    have m := (q.pieces n l).motion
    have k := p.motion
    rw [← q.begin l] at k
    have j := p.finish
    rw [← q.begin l,← q.linked.1 n l] at j
    refine ⟨append_path k m j,?_,?_⟩
    · exact append_right k j m.order
    intro r hr t ht
    rw [Splice.prefixPath]
    rcases Nat.lt_succ_iff.mp hr |>.lt_or_eq with u|u
    · rw [append_left m (ht.2.trans (q.before u l))]
      exact p.agrees _ u _ ht
    subst r
    exact append_right k j ht.1

theorem Valid.trajectory (q : Valid D y i δ g H) :
    Trajectory D (first H) (last H) (trace H) := by
  rw [← q.complete]
  exact (q.prefixPath le_rfl).motion

theorem Valid.agrees (q : Valid D y i δ g H) {n : ℕ} (l : n < Join.length H)
    {t : ℝ} (ht : t ∈ Icc (beginAt (entry H n)) (endAt (entry H n))) :
    trace H t = path (entry H n) t :=
  (q.prefixPath le_rfl).agrees n l _ ht

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
