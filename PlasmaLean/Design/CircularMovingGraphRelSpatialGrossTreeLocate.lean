/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFlatten

/-! # Identifying the unique piece at a time away from joins -/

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

theorem Orderly.when_active (q : Orderly D H) {n : ℕ} (p : Active H t n) :
    t ∈ Icc (first H) (last H) :=
  ⟨(q.bounds p.1).1.trans p.2.1,p.2.2.trans (q.bounds p.1).2⟩

theorem Orderly.select (q : Orderly D H) (l : t ∈ Icc (first H) (last H)) :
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

theorem Orderly.ordered (q : Orderly D H) (a : NoJoin H t)
    {m n : ℕ} (hm : Active H t m) (hn : Active H t n) : m ≤ n := by
  by_contra! d
  exact a n (lt_of_le_of_lt d hm.1)
    (le_antisymm ((q.before d hm.1).trans hm.2.1) hn.2.2)

theorem Orderly.unique (q : Orderly D H) (a : NoJoin H t)
    {m n : ℕ} (hm : Active H t m) (hn : Active H t n) : m = n :=
  le_antisymm (q.ordered a hm hn) (q.ordered a hn hm)

theorem Orderly.local (q : Orderly D H) (b : Interior H t)
    {n : ℕ} (k : Active H t n) : trace H =ᶠ[𝓝 t] path (entry H n) := by
  have a := Icc_mem_nhds (k.2.1.lt_of_ne (b _).1) (k.2.2.lt_of_ne (b _).2.symm)
  filter_upwards [a] with r hr
  exact q.agrees k.1 hr

theorem Orderly.count (q : Orderly D H) (b : NoJoin H t) (U : Set Space) :
    ∑ n ∈ Finset.range (Join.length H), (sight token t U).indicator (1 : Code → ℝ≥0∞)
      (entry H n) = (occupied token t U).indicator 1 H := by
  by_cases l : t ∈ Icc (first H) (last H)
  · obtain ⟨n,k⟩ := q.select l
    have eq : entry H n ∈ sight token t U ↔ H ∈ occupied token t U := by
      simp only [sight,Splice.occupied,mem_ofPred_eq,q.agrees k.1 k.2,k.2.1,k.2.2,l.1,l.2,true_and]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr k.1)]
    · by_cases u : H ∈ occupied token t U
      · rw [indicator_of_mem (eq.mpr u),indicator_of_mem u]
        rfl
      rw [indicator_of_notMem (mt eq.mp u),indicator_of_notMem u]
    intro j hj ne
    apply indicator_of_notMem
    exact fun u => ne (q.unique b ⟨Finset.mem_range.mp hj,u.1,u.2.1⟩ k)
  rw [indicator_of_notMem (show H ∉ occupied token t U from fun u => l ⟨u.1,u.2.1⟩)]
  exact Finset.sum_eq_zero fun n hn => indicator_of_notMem
    (show entry H n ∉ sight token t U from fun u =>
      l (q.when_active ⟨Finset.mem_range.mp hn,u.1,u.2.1⟩)) _


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
