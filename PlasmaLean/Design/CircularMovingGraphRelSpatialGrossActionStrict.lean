/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSplit

/-! # Positivity of the finite family of action prices -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {m : Family} {j : Bill} {s t : Time}
variable {S : Finset Time} {ι : Type} {T : Finset ι} {l : ι → Ticket}

theorem Prices.strict (p : Prices K m j) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Ticket) (d : ∀ i ∈ T, (l i).in_grid S)
    (h : ∀ γ, 0 < totalDue K S g T l γ) :
    0 ≤ (∑ i ∈ S, m i (g i)) + ∑ i ∈ T, (l i).price j := by
  induction S using Finset.induction_on_max generalizing g l with
  | empty =>
    have u : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun ⟨i,hi⟩ =>
      Finset.notMem_empty _ (d i hi).1
    simp [u]
  | insert t S above ih =>
    have n : t ∉ S := fun a => (above _ a).false
    simp only [totalDue,Finset.sum_insert n] at h ⊢
    by_cases a : S.Nonempty
    · let s := S.max' a
      have hs : s ∈ S := Finset.max'_mem S a
      have top (i) (hi : i ∈ S) : i ≤ s := Finset.le_max' _ i hi
      have st := above s hs
      let q (i) := (l i).clip s
      obtain ⟨left,right⟩ := p.split top st d
      have e (γ) : 0 < totalDue K S g T q γ + g t (γ.val t) +
          (due T l t).cost (γ.val s) (γ.val t) := by
        unfold totalDue q
        linarith only [h γ,left γ]
      obtain ⟨v,c,w,r⟩ := reduceFee p.base.compact p.base.nonempty p.time st (g t)
        (due T l t) (continuous_totalDue _ _ _ _ _) (past_totalDue _ _ _ _ top) e
      have k := ih (fun i => g i + if i = s then v else 0) q
        (fun i hi => (l i).mem_clip hs top st (d i hi)) (by
          intro γ
          have pay (i : Time) : (if i = s then v else 0) (γ.val i) =
              if i = s then v (γ.val i) else 0 := by split <;> rfl
          simp only [totalDue,add_apply,pay,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hs]
          have z := r γ
          unfold totalDue at z
          linarith only [z])
      simp only [map_add,apply_ite (m _) _ _ _,map_zero,Finset.sum_add_distrib,
        Finset.sum_ite_eq',ite_eq_left hs] at k
      have u := p.pays s t st.le _ v c
      have b := p.base.mono t w
      rw [right]
      unfold q at k
      linarith only [k,u,b]
    have e (i) (hi : i ∈ T) : (l i).a = t ∧ (l i).b = t := by
      have z := d i hi
      simpa only [Ticket.in_grid,Finset.not_nonempty_iff_eq_empty.mp a,Finset.mem_insert,
        Finset.notMem_empty,or_false] using z
    have z : ∑ i ∈ T, (l i).price j = 0 := Finset.sum_eq_zero fun i hi => by
      rw [Ticket.price,(e i hi).1,(e i hi).2,p.self]
    rw [Finset.not_nonempty_iff_eq_empty.mp a,Finset.sum_empty,add_zero,z,add_zero]
    apply p.base.positive
    intro x hx
    have m := h ⟨_,constant hx⟩
    simpa [Ticket.value,Fee.self,Finset.not_nonempty_iff_eq_empty.mp a] using m.le

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
