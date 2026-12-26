/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceModes

/-! # Prescribed base traces for the two graph interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric Stress

theorem base_graphs (i o : CurvedFace) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    {I : Space → Space} (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y) :
    i.OnGraphs o 1 j (synthesis 19 0) (synthesis 19 0)
      (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map)
      (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map) := by
  obtain ⟨P,op,sp,cp⟩ := cf.regular
  obtain ⟨Q,oq,sq,cq⟩ := cg.regular
  have u : closure (core i.R i.z) ⊆ P :=
    fun _ m => sp ⟨m,inside (subset_closure (nest m))⟩
  have v : closure (core o.R o.z) \ core i.R i.z ⊆ Q := fun _ m => sq ⟨m,inside m.1⟩
  have d : StackDomains i.R i.z o.R o.z P Q K := by
    refine { dom with first := u, middle := v, inside := ?_, outside := ?_ }
    · rintro _ ⟨q,rfl⟩
      have y : i.toTestFace.map q ∈ closure (core i.R i.z) := by
        rw [i.closure_core_eq oi]
        exact .inr (mem_range_self q)
      exact ⟨u y,v ⟨subset_closure (nest y),fun m => pathComponentIn_subset m (mem_range_self q)⟩⟩
    · rintro _ ⟨q,rfl⟩
      have y : o.toTestFace.map q ∈ closure (core o.R o.z) := by
        rw [o.closure_core_eq oo]
        exact .inr (mem_range_self q)
      exact ⟨v ⟨y,fun m => pathComponentIn_subset (dom.nested m) (mem_range_self q)⟩,
        interior_subset (inside y)⟩
  have coreV : SideVacuum P (core i.R i.z) F := by
    have e (x) (m : x ∈ core i.R i.z) := vf x ⟨m,inside (subset_closure (dom.nested m))⟩
    exact ⟨op,cp.of_le (by norm_num),fun x m => (e x m).2,fun x m => (e x m).1⟩
  have shellV : SideVacuum Q (core o.R o.z \ closure (core i.R i.z)) G := by
    have e (x) (m : x ∈ core o.R o.z \ closure (core i.R i.z)) :=
      vg x ⟨⟨m.1,fun z => m.2 (subset_closure z)⟩,inside (subset_closure m.1)⟩
    exact ⟨oq,cq.of_le (by norm_num),fun x m => (e x m).2,fun x m => (e x m).1⟩
  unfold CurvedFace.OnGraphs
  rw [i.chart_zero (s := 19) (by norm_num),o.chart_zero (s := 19) (by norm_num)]
  refine ⟨⟨i.R,i.z,o.R,o.z,P,Q,F,G,a,ma,d,nest,inside,coreV,shellV,?_,?_,?_,?_,
    ?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro q
    rw [one_smul]
    exact fi q
  · intro q
    rw [one_smul]
    exact gi q
  · intro q
    rw [one_smul]
    exact go q
  · intro q
    rw [agree,one_smul]
    have e := base (show o.toTestFace.map q ∈ (core o.R o.z)ᶜ from
      fun m => pathComponentIn_subset m (mem_range_self q))
    exact e.symm.trans (ho q)
  · intro q
    rw [one_smul]
    exact ⟨_,i.components.1 q⟩
  · intro q
    rw [one_smul]
    exact ⟨_,i.components.2 q⟩
  · intro q
    rw [one_smul]
    exact ⟨_,o.components.1 q⟩
  · intro q
    rw [one_smul]
    exact ⟨_,o.components.2 q⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
