/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionTicket

/-! # Simultaneous refinement of all observation intervals -/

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

def due (T : Finset ι) (l : ι → Ticket) (t : Time) : Fee :=
  collect (T.filter (fun i => (l i).ends t)) (fun i => (l i).field)

theorem Prices.split (p : Prices K m j)
    (hs : ∀ u ∈ S, u ≤ s) (st : s < t)
    (d : ∀ i ∈ T, (l i).in_grid (insert t S)) :
    (∀ γ : ↥(paths K), (∑ i ∈ T, (l i).value γ.val) ≤
      (∑ i ∈ T, ((l i).clip s).value γ.val) + (due T l t).cost (γ.val s) (γ.val t)) ∧
    ∑ i ∈ T, (l i).price j =
      (∑ i ∈ T, ((l i).clip s).price j) + j.quote s t (due T l t) := by
  have h (u) (k : u ∈ insert t S) : u ≤ s ∨ u = t :=
    (Finset.mem_insert.mp k).symm.imp_left (hs u)
  have z (i) (e : i ∈ T) := (l i).split p st (h _ (d i e).1) (h _ (d i e).2)
  constructor
  · intro γ
    rw [due,collect_cost,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have k := z i hi γ
    dsimp only at k
    split
    · rename_i u
      rw [ite_eq_left u] at k
      exact k.1
    rename_i u
    rw [ite_eq_right u] at k
    rw [add_zero,k.1]
  obtain ⟨x,hx⟩ := p.base.nonempty
  simp only [due,Bill.sum,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have k := z i hi ⟨_,constant hx⟩
  dsimp only at k
  split
  · rename_i u
    rw [ite_eq_left u] at k
    exact k.2
  rename_i u
  rw [ite_eq_right u] at k
  rw [add_zero,k.2]

def totalDue (K : Set (ℝ × Space)) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Ticket) (γ : ↥(paths K)) :=
  (∑ i ∈ S, g i (γ.val i)) + ∑ i ∈ T, (l i).value γ.val

theorem continuous_totalDue (K : Set (ℝ × Space)) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Ticket) : Continuous (totalDue K S g T l) :=
  (continuous_finsetSum _ fun i _ => (g i).continuous.comp (atTime K i).continuous).add
    (continuous_finsetSum _ fun i _ => (l i).field.continuous_cost
      (atTime K _).continuous (atTime K _).continuous)

theorem past_totalDue (K : Set (ℝ × Space)) (g : Time → Test)
    (T : Finset ι) (l : ι → Ticket) (hs : ∀ u ∈ S, u ≤ s) :
    Past K s (totalDue K S g T (fun i => (l i).clip s)) := by
  intro γ δ h
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i hi => congrArg (g i) (h _ (hs i hi)))
    (Finset.sum_congr rfl fun i _ => congrArg₂ ((l i).field.cost)
      (h (min (l i).a s) (min_le_right _ _)) (h (min (l i).b s) (min_le_right _ _)))

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
