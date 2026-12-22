/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClosestHeight

/-! # Uniform smoothness interval for the closest normal height -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric CircleEquation

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.height_slab (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ) :
    ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ 1 (Function.uncurry (i.closestHeight Φ)) {p | |p.2| < δ} := by
  let H := Function.uncurry (i.closestHeight Φ)
  let S := {p | ContDiffAt ℝ 1 H p}
  have sub : angularCell ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((i.closest_local h p).1.eventually (by simp))
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,_,ov,su,sv,inc⟩ := generalized_tube_lemma cp isCompact_singleton isOpen_interior sub
  obtain ⟨δ,pd,vd⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (sv (mem_singleton _)))
  refine ⟨δ,pd,?_⟩
  rintro ⟨q,t⟩ ht
  obtain ⟨p,hp,eq⟩ := i.tube_cell 0 q
  have same : i.toTestFace.map q = i.toTestFace.map p := by simpa [tube,ray] using eq.symm
  obtain ⟨m,n,e⟩ := i.emb.injective q p same
  let v : Plane := (2*π*m,2*π*n)
  have per (x) : i.toTestFace.map (x+v) = i.toTestFace.map x :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ x m n
  have reg : ContDiffAt ℝ 1 H (p,t) :=
    interior_subset (inc (show (p,t) ∈ U ×ˢ V from
      ⟨su hp,vd (by simpa [mem_ball,Real.dist_eq] using (show |t| < δ from ht))⟩))
  let T := fun x : Plane × ℝ => (x.1 + v,x.2)
  have law : H ∘ T = H := funext fun x => i.closest_descends Φ x.2 _ _ (per x.1)
  have tr : T (q,t) = (p,t) := Prod.ext e.symm rfl
  rw [← tr] at reg
  have c := reg.comp (q,t) (show ContDiffAt ℝ 1 T (q,t) by unfold T; fun_prop)
  rw [law] at c
  exact c.contDiffWithinAt

end PlasmaLean.Circular.Construction.Flow.Persist
