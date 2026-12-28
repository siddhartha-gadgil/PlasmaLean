/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCode

/-! # Clock arithmetic for recursively joined segments -/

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

theorem Orderly.initial (q : Orderly D H) :
    left (entry H 0) = origin H := q.linked.1 0 q.positive

theorem Orderly.complete (q : Orderly D H) :
    instant H (Join.length H) = last H :=
  congrArg Prod.fst (q.linked.2 _ rfl).symm

theorem Orderly.begin (q : Orderly D H) {n : ℕ} (l : n < Join.length H) :
    beginAt (entry H n) = instant H n :=
  congrArg Prod.fst (q.linked.1 _ l)

theorem Orderly.strict (q : Orderly D H) {n : ℕ} (l : n < Join.length H) :
    instant H n < instant H (n+1) := by
  rw [← q.begin l]
  exact q.increases _ l

theorem Orderly.mono (q : Orderly D H) {m n : ℕ} (r : m ≤ n)
    (l : n ≤ Join.length H) : instant H m ≤ instant H n := by
  induction r with
  | refl => exact le_rfl
  | step _ ih => exact (ih (Nat.le_of_succ_le l)).trans (q.strict l).le

theorem Orderly.increasing (q : Orderly D H) {m n : ℕ} (r : m < n)
    (l : n ≤ Join.length H) : instant H m < instant H n :=
  (q.strict (lt_of_lt_of_le r l)).trans_le (q.mono r l)

theorem Orderly.live (q : Orderly D H) :
    first H < last H := by
  rw [← q.complete]
  exact q.increasing q.positive le_rfl

theorem Orderly.bounds (q : Orderly D H) {n : ℕ} (l : n < Join.length H) :
    first H ≤ beginAt (entry H n) ∧ endAt (entry H n) ≤ last H := by
  rw [q.begin l,← q.complete]
  exact ⟨q.mono (Nat.zero_le _) l.le,q.mono (Nat.succ_le_of_lt l) le_rfl⟩

theorem Orderly.before (q : Orderly D H) {m n : ℕ}
    (r : m < n) (l : n < Join.length H) : endAt (entry H m) ≤ beginAt (entry H n) := by
  rw [q.begin l]
  exact q.mono r l.le


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
