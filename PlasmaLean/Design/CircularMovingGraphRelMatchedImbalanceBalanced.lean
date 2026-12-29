/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceCutoff

/-! # Each device layer separately carries zero force and torque -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


theorem closed_layer (b : Surface O) (r : ℝ) : IsCompact (cthickening r (frontier O)) := by
  have c : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  exact c.cthickening

namespace Tubes
variable (t : Tubes P r)
include t

theorem separate : Disjoint (cthickening r (frontier (Mollifier.inside v)))
    (cthickening r (frontier (outsideRegion v))) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  rw [cthickening_eq_biUnion_closedBall _ t.positive.le,isClosed_frontier.closure_eq] at hx
  obtain ⟨a,j⟩ := mem_iUnion.mp hx
  obtain ⟨i,k⟩ := mem_iUnion.mp j
  have e : a ∈ cthickening r (cthickening r (frontier (outsideRegion v))) :=
    mem_cthickening_of_dist_le _ _ _ _ hy (by rw [dist_comm]; exact mem_closedBall.mp k)
  apply t.apart _ (frontier_subset_closure i)
  rw [two_mul]
  exact cthickening_cthickening_subset t.positive.le t.positive.le _ e

theorem select {I O : Set Space} (i : IsCompact I) (o : IsCompact O)
    (d : Disjoint I O) (j : cthickening r (faces v) = I ∪ O)
    {F G : Space → Space} (u : Ray.Load F) (f : ∀ x ∉ I, F x = 0)
    (g : ∀ x ∉ O, G x = 0) (h : P.total r = F+G) :
    Ray.Balanced F := by
  have sub : I ⊆ v.W ∩ Oᶜ := fun _ k =>
    ⟨t.wall_layer (j.symm ▸ Or.inl k),disjoint_left.mp d k⟩
  obtain ⟨χ,c,_,one,a,b⟩ := i.exists_contDiff_cutoff_eventuallyEq_one
    (v.wall.wall.op.inter o.isClosed.isOpen_compl) sub
  have z (x) (k : x ∈ O) : x ∉ tsupport χ := fun m => (b m).2 k
  refine t.local_balanced (c.of_le (by simp)) a (b.trans inter_subset_left) ?_ u ?_
  · intro x m
    rw [j] at m
    rcases m with m|m
    · have q : χ =ᶠ[𝓝 x] fun _ => 1 := one x m
      rw [q.fderiv_eq,fderiv_const_apply]
    exact fderiv_of_notMem_tsupport ℝ (z x m)
  intro x
  rw [h,Pi.add_apply]
  by_cases m : x ∈ O
  · rw [image_eq_zero_of_notMem_tsupport (z x m),zero_smul]
    exact f x (disjoint_left.mp d.symm m)
  rw [g x m,add_zero]
  by_cases n : x ∈ I
  · rw [(one x n).self_of_nhds,one_smul]
  rw [f x n,smul_zero]

theorem balanced :
    Ray.Balanced (P.innerForce r) ∧ Ray.Balanced (P.outerForce r) := by
  have i := closed_layer (innerFace v) r
  have o := closed_layer (outerFace v) r
  have u : Ray.Load (P.innerForce r) :=
    ⟨P.inner.regular t.positive,P.inner.support t.positive⟩
  have w : Ray.Load (P.outerForce r) :=
    ⟨P.outer.regular t.positive,P.outer.support t.positive⟩
  have f : ∀ x ∉ cthickening r (frontier (Mollifier.inside v)), P.innerForce r x = 0 :=
    fun _ => P.inner.off t.positive
  have g : ∀ x ∉ cthickening r (frontier (outsideRegion v)), P.outerForce r x = 0 :=
    fun _ => P.outer.off t.positive
  exact ⟨t.select i o t.separate (cthickening_union _ _ _) u f g rfl,
    t.select o i t.separate.symm ((cthickening_union _ _ _).trans (union_comm _ _))
      w g f (add_comm _ _)⟩

end Tubes

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
