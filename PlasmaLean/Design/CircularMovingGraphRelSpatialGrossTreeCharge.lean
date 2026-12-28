/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreePack

/-! # Charging disjoint disturbed intervals to child histories -/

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
variable {a b r s z : ℝ} {U T : Set ℝ} {X : ℝ → Space}
variable {F G : Finset (ℝ × ℝ)} {cap : ℕ}

open Classical

def touching (F : Finset (ℝ × ℝ)) (t : ℝ) :=
  F.filter (fun p => t ∈ spanOf p)

theorem Pack.touch (p : Pack δ T u F) (t : ℝ) :
    (touching F t).card ≤ if t ∈ T then 1 else 0 := by
  split_ifs with k
  · rw [Finset.card_le_one]
    intro a l b m
    obtain ⟨l,j⟩ := Finset.mem_filter.mp l
    obtain ⟨m,r⟩ := Finset.mem_filter.mp m
    by_contra h
    exact disjoint_left.mp (p.separated a l b m h) j r
  · suffices touching F t = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro a l
    obtain ⟨m,w⟩ := Finset.mem_filter.mp l
    exact k (p.within a m w)

theorem Aligned.packCount_le (p : Aligned v δ u) (d : 0 ≤ δ)
    (m : Trajectory D (beginAt u) (endAt u) (path u)) :
    packCount δ T cap u ≤ (if beginAt u ∈ T then 1 else 0) + (if endAt u ∈ T then 1 else 0) := by
  obtain ⟨F,b,r⟩ := packCount_attained (δ := δ) (u := u) (T := T) (cap := cap)
  have z : F ⊆ touching F (beginAt u) ∪ touching F (endAt u) := by
    intro a l
    apply Finset.mem_union.mpr
    rcases p.endpoint d m (b.bad a l) with k|k
    · exact Or.inl (Finset.mem_filter.mpr ⟨l,k⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨l,k⟩)
  rw [← r]
  exact (Finset.card_le_card z).trans ((Finset.card_union_le _ _).trans
    (add_le_add (b.touch _) (b.touch _)))

theorem Orderly.packCount_le (p : Orderly D H) (d : 0 ≤ δ) :
    packCount δ T cap (flatten H) ≤
      ∑ n ∈ Finset.range (Join.length H), packCount δ T cap (entry H n) := by
  obtain ⟨F,b,r⟩ := packCount_attained (δ := δ) (u := flatten H) (T := T) (cap := cap)
  let G := fun n => F.filter (fun a => Disturbed δ (spanOf a) (entry H n))
  have z : F ⊆ (Finset.range (Join.length H)).biUnion G := by
    intro a l
    obtain ⟨n,j,e⟩ := p.disturbed d (b.bad a l)
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr j,Finset.mem_filter.mpr ⟨l,e⟩⟩
  rw [← r]
  refine (Finset.card_le_card z).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun n _ => le_packCount_iff.mpr ?_
  have f : G n ⊆ F := Finset.filter_subset _ _
  have g := b.restrict f
  refine ⟨(Finset.card_le_card f).trans (r.le.trans packCount_bounded),G n,
    ⟨g.within,g.separated,?_⟩,rfl⟩
  exact fun _ l => (Finset.mem_filter.mp l).2


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
