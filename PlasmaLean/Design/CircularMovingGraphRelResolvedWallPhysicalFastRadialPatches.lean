/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrial

/-! # Almost full disjoint smooth spatial weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


/-- Disjoint weights, each with a plateau in its own ball. -/
structure Patches (s : Finset Space) (U : Set Space) (d : ℝ)
    (E : Set Space) (g : Space → Space → ℝ) : Prop where
  smooth : ∀ i ∈ s, ContDiff ℝ 1 (g i)
  range : ∀ i ∈ s, ∀ z, g i z ∈ Icc (0:ℝ) 1
  inside : ∀ i ∈ s, tsupport (g i) ⊆ U ∩ ball i d
  separate : (↑s : Set Space).PairwiseDisjoint (fun i => tsupport (g i))
  plateau : ∀ z ∈ U, z ∉ E → (∃ i ∈ s, z ∈ ball i d) → ∃ i ∈ s, g i z = 1

theorem patches (s : Finset Space) (d : ℝ) {U : Set Space} (h : IsOpen U)
    {δ : ℝ} (p : 0 < δ) :
    ∃ E : Set Space, MeasurableSet E ∧ volume E ≠ ⊤ ∧ volume.real E ≤ δ ∧
      ∃ g, Patches s U d E g := by
  induction s using Finset.induction_on generalizing U δ with
  | empty =>
    exact ⟨∅,MeasurableSet.empty,by simp,by simpa using p.le,0,by constructor <;> simp⟩
  | @insert i s n ih =>
    have o : IsOpen (U ∩ ball i d) := h.inter isOpen_ball
    have m := (measure_mono (μ:=volume) (show U ∩ ball i d ⊆ ball i d from inter_subset_right)).trans_lt
      measure_ball_lt_top
    obtain ⟨K,hK,k,hc⟩ := o.measurableSet.exists_isCompact_sdiff_lt m.ne
      (ENNReal.ofReal_pos.mpr (half_pos p)).ne'
    obtain ⟨V,g,r,a⟩ := normal_exists_closure_subset k.isClosed o hK
    obtain ⟨f,c,b,j,u⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1) g k.isClosed r
    have l : tsupport f ⊆ U ∩ ball i d := by simpa only [tsupport,j] using a
    obtain ⟨E,me,fe,e,G,q⟩ := ih (h.sdiff (isClosed_tsupport f)) (half_pos p)
    refine ⟨((U ∩ ball i d) \ K) ∪ E,(o.measurableSet.diff k.measurableSet).union me,
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨hc.trans_le le_top,lt_top_iff_ne_top.mpr fe⟩) |>.ne,?_,Function.update G i f,?_⟩
    · exact (measureReal_union_le _ _).trans
        ((add_le_add (ENNReal.toReal_lt_of_lt_ofReal hc).le e).trans_eq (add_halves _))
    have hi (x) (a : x ∈ s) : x ≠ i := by rintro rfl; contradiction
    constructor

    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|a
      · simpa using c
      rw [Function.update_of_ne (hi x a)]
      exact q.smooth x a
    · intro x hx z
      rcases Finset.mem_insert.mp hx with rfl|a
      · rw [Function.update_self]
        exact b ⟨z,rfl⟩
      rw [Function.update_of_ne (hi x a)]
      exact q.range x a z
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|a
      · simpa only [Function.update_self] using l
      rw [Function.update_of_ne (hi x a)]
      exact fun z hz => ⟨(q.inside x a hz).1.1,(q.inside x a hz).2⟩
    · rw [Finset.coe_insert,pairwiseDisjoint_insert]
      constructor
      · intro x hx y hy e
        simp only [Function.onFun]
        rw [Function.update_of_ne (hi x hx),Function.update_of_ne (hi y hy)]
        exact q.separate hx hy e
      intro x hx ne
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact Set.disjoint_left.mpr fun z a t => (q.inside x hx t).1.2 a
    · intro z hz he a
      by_cases y : z ∈ ball i d
      · exact ⟨i,Finset.mem_insert_self ..,by
          rw [Function.update_self]
          exact (u z).mp (by_contra fun t => he (Or.inl ⟨⟨hz,y⟩,t⟩))⟩
      obtain ⟨x,hx,e⟩ := q.plateau z ⟨hz,fun t => y (l t).2⟩ (fun t => he (Or.inr t)) (by
        obtain ⟨j,hj,m⟩ := a
        exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun r => y (r ▸ m)),m⟩)
      exact ⟨x,Finset.mem_insert_of_mem hx,by rwa [Function.update_of_ne (hi x hx)]⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
