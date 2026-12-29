/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySplit

/-! # A compactly supported symmetric stress in any connected open set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {K U V W : Set Space} {ψ : Space → ℝ} {x : Space} {f : Space → Space}

/-- Local properties of open sets, stable under binary unions, suffice
on an open neighbourhood of a compact set. -/
theorem open_induction (c : IsCompact K) (P : Set Space → Prop)
    (start : ∃ W, IsOpen W ∧ P W)
    (combine : ∀ V W, IsOpen V → IsOpen W → P V → P W → P (V ∪ W))
    (locality : ∀ x ∈ K, ∃ V, IsOpen V ∧ x ∈ V ∧ P V) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ P V := by
  apply c.induction_on (p := fun s => ∃ V, IsOpen V ∧ s ⊆ V ∧ P V)
  · obtain ⟨W,o,h⟩ := start
    exact ⟨W,o,empty_subset _,h⟩
  · rintro s t e ⟨V,o,b,h⟩
    exact ⟨V,o,e.trans b,h⟩
  · rintro _ _ ⟨V,o,b,h⟩ ⟨W,p,d,k⟩
    exact ⟨V∪W,o.union p,union_subset_union b d,combine _ _ o p h k⟩
  · intro y hy
    obtain ⟨V,o,m,h⟩ := locality y hy
    exact ⟨V,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),V,o,Subset.rfl,h⟩

def Movable (U : Set Space) (ψ : Space → ℝ) (V : Set Space) :=
  ∀ f : Space → Space, Load f → tsupport f ⊆ V → Resolves U (fun z => f z - deposit ψ f z)

theorem Movable.union (a : Anchor ψ) (o : IsOpen V) (p : IsOpen W)
    (l : Movable U ψ V) (r : Movable U ψ W) :
    Movable U ψ (V ∪ W) := by
  intro f h s
  obtain ⟨g,k,c,d,u,v,rfl⟩ := h.split o p s
  have e (z : Space) : g z + k z - deposit ψ (fun y => g y + k y) z =
      (g z - deposit ψ g z) + (k z - deposit ψ k z) := by
    rw [deposit_add a c d]
    abel
  simp_rw [e]
  exact (l g c u).add (r k d v)

theorem move_open (o : IsOpen U) (k : IsPreconnected U) (a : Near U x ψ)
    {y : Space} (hy : y ∈ U) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ Movable U ψ V := by
  obtain ⟨φ,q⟩ := nearby o hy
  obtain ⟨V,v,c,s,m,i⟩ := q.patch
  refine ⟨V,v,m,?_⟩
  intro f h l
  have t : Resolves U (fun z => f z - deposit φ f z) :=
    .of_convex q.anchor (balance q.anchor h) c s i
      ((tsupport_sub _ _).trans (union_subset l ((deposit_support _ _).trans i)))
  exact t.trans (connected_move o k q a h)

theorem to_anchor (o : IsOpen U) (k : IsPreconnected U) (a : Near U x ψ)
    (h : Load f) (s : tsupport f ⊆ U) :
    Resolves U (fun z => f z - deposit ψ f z) := by
  obtain ⟨_,_,_,u,m,_⟩ := a.patch
  obtain ⟨V,v,_,b⟩ := move_open o k a (u m)
  obtain ⟨_,_,d,t⟩ := open_induction h.compact.isCompact (Movable U ψ)
    ⟨V,v,b⟩ (fun _ _ => Movable.union a.anchor)
    (fun _ q => move_open o k a (s q))
  exact t f h d

/-- Zero resultant and torque suffice in *every* connected open
domain. The resulting smooth symmetric tensor is supported on a
compact subset of the domain. -/
theorem solve_open (o : IsOpen U) (k : IsConnected U) (h : Balanced f)
    (s : tsupport f ⊆ U) : Resolves U f := by
  obtain ⟨x,hx⟩ := k.nonempty
  obtain ⟨ψ,a⟩ := nearby o hx
  obtain ⟨_,_,c,b,_,e⟩ := a.patch
  have r := to_anchor o k.isPreconnected a h.load s
  have t : Resolves U (deposit ψ f) :=
    .of_convex a.anchor (deposit_balanced a.anchor h) c b e
      ((deposit_support _ _).trans e)
  simpa only [sub_add_cancel] using r.add t

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
