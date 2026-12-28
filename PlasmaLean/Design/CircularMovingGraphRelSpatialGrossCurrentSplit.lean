/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentLeg

/-! # Collecting the vector tests on the final leg of a finite grid -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {m : Family} {j : Functional} {s t : Time}
variable {S : Finset Time} {ι : Type} {T : Finset ι} {l : ι → Leg}

def active (T : Finset ι) (l : ι → Leg) (t : Time) : Field :=
  combine (T.filter (fun i => (l i).ends t)) (fun i => (l i).field)

theorem Priced.split (p : Priced K m j)
    (hs : ∀ u ∈ S, u ≤ s) (st : s < t)
    (d : ∀ i ∈ T, (l i).in_grid (insert t S)) :
    (∀ γ : ↥(paths K), (∑ i ∈ T, (l i).value γ.val) ≤
      (∑ i ∈ T, ((l i).clip s).value γ.val) + cost (active T l t) (γ.val s) (γ.val t)) ∧
    ∑ i ∈ T, (l i).price j =
      (∑ i ∈ T, ((l i).clip s).price j) + j s t (active T l t).v := by
  have h (u) (k : u ∈ insert t S) : u ≤ s ∨ u = t :=
    (Finset.mem_insert.mp k).symm.imp_left (hs u)
  have z (i) (e : i ∈ T) := (l i).split p st (h _ (d i e).1) (h _ (d i e).2)
  constructor
  · intro γ
    rw [active,cost_sum,Finset.sum_filter,← Finset.sum_add_distrib]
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
  simp only [active,combine,map_sum,Finset.sum_filter,← Finset.sum_add_distrib]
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
  rw [map_zero,add_zero,k.2]

def bill (K : Set (ℝ × Space)) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Leg) (γ : ↥(paths K)) :=
  (∑ i ∈ S, g i (γ.val i)) + ∑ i ∈ T, (l i).value γ.val

theorem continuous_bill (K : Set (ℝ × Space)) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Leg) : Continuous (bill K S g T l) :=
  (continuous_finsetSum _ fun i _ => (g i).continuous.comp (atTime K i).continuous).add
    (continuous_finsetSum _ fun i _ => continuous_cost (l i).field
      (atTime K _).continuous (atTime K _).continuous)

theorem past_bill (K : Set (ℝ × Space)) (g : Time → Test)
    (T : Finset ι) (l : ι → Leg) (hs : ∀ u ∈ S, u ≤ s) :
    Past K s (bill K S g T (fun i => (l i).clip s)) := by
  intro γ δ h
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i hi => congrArg (g i) (h _ (hs i hi)))
    (Finset.sum_congr rfl fun i _ => congrArg₂ (cost (l i).field)
      (h (min (l i).a s) (min_le_right _ _)) (h (min (l i).b s) (min_le_right _ _)))

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
