/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTrace

/-! # The unique live segment at each specified observation time -/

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

def Active (H : Route S) (t : ℝ) (n : ℕ) :=
  n < Join.length H ∧ t ∈ Icc (beginAt (entry H n)) (endAt (entry H n))

def NoJoin (H : Route S) (t : ℝ) :=
  ∀ n, n+1 < Join.length H → endAt (entry H n) ≠ t

theorem Valid.when_active (q : Valid D y i δ g H) {n : ℕ} (p : Active H t n) :
    t ∈ Icc (first H) (last H) :=
  ⟨(q.bounds p.1).1.trans p.2.1,p.2.2.trans (q.bounds p.1).2⟩

theorem Valid.select (q : Valid D y i δ g H) (l : t ∈ Icc (first H) (last H)) :
    ∃ n, Active H t n := by
  have b : Join.length H - 1 + 1 = Join.length H := Nat.sub_add_cancel q.positive
  have e : ∃ n, t ≤ instant H (n+1) :=
    ⟨Join.length H - 1,by rw [b,q.complete]; exact l.2⟩
  have k : Nat.find e < Join.length H :=
    lt_of_le_of_lt (Nat.find_min' e (m:=Join.length H - 1)
      (by rw [b,q.complete]; exact l.2)) (Nat.sub_lt q.positive Nat.one_pos)
  refine ⟨Nat.find e,k,?_,Nat.find_spec e⟩
  rw [q.begin k]
  cases f : Nat.find e with
  | zero => exact l.1
  | succ n => exact le_of_not_ge (Nat.find_min e (m:=n) (by rw [f]; exact Nat.lt_succ_self _))

theorem Valid.ordered (q : Valid D y i δ g H) (a : NoJoin H t)
    {m n : ℕ} (hm : Active H t m) (hn : Active H t n) : m ≤ n := by
  by_contra! d
  exact a n (lt_of_le_of_lt d hm.1)
    (le_antisymm ((q.before d hm.1).trans hm.2.1) hn.2.2)

theorem Valid.unique (q : Valid D y i δ g H) (a : NoJoin H t)
    {m n : ℕ} (hm : Active H t m) (hn : Active H t n) : m = n :=
  le_antisymm (q.ordered a hm hn) (q.ordered a hn hm)

theorem only_one (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) (t : ℝ) :
    ∀ᵐ H ∂P, t ∈ Icc (first H) (last H) → ∃! n, Active H t n := by
  filter_upwards [valid r j,avoid r j t] with H q b
  intro l
  obtain ⟨n,p⟩ := q.select l
  exact ⟨n,p,fun _ o => q.unique b o p⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
