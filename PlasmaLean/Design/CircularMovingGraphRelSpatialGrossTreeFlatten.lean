/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeOrder

/-! # Flattening successive histories preserves causality and endpoints -/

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

theorem Orderly.prefixPath (q : Orderly D H) {n : ℕ} (l : n ≤ Join.length H) :
    Prefix D H n := by
  induction n with
  | zero =>
    have h := q.motion 0 q.positive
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
    have m := q.motion n l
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

theorem Orderly.trajectory (q : Orderly D H) :
    Trajectory D (first H) (last H) (trace H) := by
  rw [← q.complete]
  exact (q.prefixPath le_rfl).motion

theorem Orderly.agrees (q : Orderly D H) {n : ℕ} (l : n < Join.length H)
    {t : ℝ} (ht : t ∈ Icc (beginAt (entry H n)) (endAt (entry H n))) :
    trace H t = path (entry H n) t :=
  (q.prefixPath le_rfl).agrees n l _ ht

theorem Orderly.trace_first (q : Orderly D H) :
    (first H,trace H (first H)) = origin H := by
  have b : first H = beginAt (entry H 0) := (q.begin q.positive).symm
  rw [b,q.agrees q.positive ⟨le_rfl,(q.motion _ q.positive).order⟩]
  exact q.initial

theorem Orderly.trace_last (q : Orderly D H) :
    (last H,trace H (last H)) = H.1 := by
  refine Prod.ext ?_ ?_
  · rfl
  change trace H (last H) = H.1.2
  rw [← q.complete]
  exact (q.prefixPath le_rfl).finish.trans (congrArg Prod.snd (q.linked.2 _ rfl).symm)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
