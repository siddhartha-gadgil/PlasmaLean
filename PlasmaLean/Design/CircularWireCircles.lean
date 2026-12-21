/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianFilaments

/-! # Selecting only circles in the correction argument -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Vacuum Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def Round (c : ℝ → Space) : Prop :=
  ∃ (y u v : Space) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    inner ℝ u v = 0 ∧ c = ringPath y u v r

theorem link_round : Round link := by
  refine ⟨coordVec 0,coordVec 0,coordVec 2,1,one_pos,?_,?_,?_,rfl⟩
  · simp [coordVec]
  · simp [coordVec]
  · simp [coordVec]

theorem Round.translate {c : ℝ → Space} (h : Round c) (w : Space) :
    Round (fun t => c t + w) := by
  obtain ⟨y,u,v,r,hr,hu,hv,ho,rfl⟩ := h
  exact ⟨y+w,u,v,r,hr,hu,hv,ho,funext fun t => add_right_comm y _ w⟩

variable {K : Set Space} [CompactSpace ↥K] {X Y : Type*} [NormedAddCommGroup Y]
  {n : ℕ} {μ : ℝ} {V : Submodule ℝ (Jet K n)} {F : X × V → Y} {W : Set (X × V)}

def circles (incl : loopSpan K n μ ≤ V) : Set (Source V) :=
  {s | ∃ c, ∃ ok : LoopOK K c, s = restrictedSource incl c ok ∧ Round c}

theorem circle_incident (incl : loopSpan K n μ ≤ V) {c : ℝ → Space}
    (ok : LoopOK K c) (rd : Round c) : unitJet incl ok ∈ incident (circles incl) := by
  let s := restrictedSource incl c ok
  refine ⟨s,⟨c,ok,rfl,rd⟩,?_⟩
  apply Subtype.ext
  have e := restricted_field incl c ok (mem_of_mem_nhds s.safe)
  simpa [s,unitJet] using e

theorem circle_solution (incl : loopSpan K n μ ≤ V)
    (sol : FiniteSolution F (circles incl) W) :
    ∃ (N : ℕ) (c : Fin N → ℝ → Space) (b : Fin N → ℝ) (x : X) (z : V),
      (∀ i, LoopOK K (c i)) ∧ (∀ i, Round (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      let B := fun y => ∑ i, filamentField μ (b i) (c i) 0 (2*π) y
      (z : Jet K n) = jet K n B ∧ (x,z) ∈ W ∧ F (x,z) = 0 := by
  obtain ⟨u,t,s,v,mem,safe,pair,evt⟩ := sol
  obtain ⟨x,b,hx,zero⟩ := evt.self_of_nhds
  choose c ok eq rd using mem
  let I := ↥u ⊕ ↥t
  let d := fun (i : I) z => c i z + v i
  have hs (i : I) : v i ∈ (restrictedSource incl (c i) (ok i)).clearance := by
    rw [← eq]
    exact safe i
  have good (i : I) : LoopOK K (d i) := (ok i).translate _ (hs i)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨_,d ∘ e,b ∘ e,x,∑ i, b i • (s i).field (v i),fun i => good (e i),
    fun i => (rd (e i)).translate _,?_,?_,hx,zero⟩
  · intro i j ne
    have dis := pair (e.injective.ne ne)
    simp only [eq] at dis
    exact dis
  let G := fun (i : I) => filamentField μ (b i) (d i) 0 (2*π)
  change V.subtypeL (∑ i, b i • (s i).field (v i)) = jet K n (fun y => ∑ i, G (e i) y)
  rw [jet_sum n (fun i => G (e i)) (fun i => (good (e i)).smooth μ (b (e i)))]
  rw [e.sum_comp (fun i => jet K n (G i)),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,eq]
  change b i • ((restrictedSource incl (c i) (ok i)).field (v i) : Jet K n) = _
  rw [restricted_field incl _ _ (hs i)]
  exact (jet_current n μ (b i) (d i) (good i)).symm

end PlasmaLean.Circular.CoilControl
