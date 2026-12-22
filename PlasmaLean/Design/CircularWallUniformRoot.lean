/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClosestHeight

/-! # Uniform uniqueness of the normal root along a smooth deformation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric CircleEquation

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.uniform_root (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (h : SmoothPath Φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ q : Plane, ∀ r : ℝ, |r| < δ →
      (i.tube (r,q) ∈ Φ s '' range i.toTestFace.map ↔ r = i.closestHeight Φ q s) := by
  let S := {p : Plane × ℝ × ℝ | i.tube (p.2.2,p.1) ∈ Φ p.2.1 '' range i.toTestFace.map ↔
    p.2.2 = i.closestHeight Φ p.1 p.2.1}
  have sub : angularCell ×ˢ ({(0,0)} : Set (ℝ × ℝ)) ⊆ interior S := by
    rintro ⟨p,u⟩ ⟨_,hu⟩
    change u = (0,0) at hu
    subst u
    have c : ContinuousAt (fun x : Plane × ℝ × ℝ => ((x.1,x.2.1),x.2.2)) (p,0,0) := by fun_prop
    exact mem_interior_iff_mem_nhds.mpr (c.eventually (i.closest_local h p).2.2)
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,_,ov,su,sv,inc⟩ := generalized_tube_lemma cp isCompact_singleton isOpen_interior sub
  obtain ⟨δ,pd,vd⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (sv (mem_singleton _)))
  refine ⟨δ,pd,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) pd] with s hs q r hr
  have sr : (s,r) ∈ V := vd (by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hs (by simpa [Real.dist_eq] using hr))
  obtain ⟨p,hp,eq⟩ := i.tube_cell 0 q
  have same : i.toTestFace.map p = i.toTestFace.map q := by simpa [tube,ray] using eq
  obtain ⟨m,n,e⟩ := i.emb.injective p q same
  let v : Plane := (2*π*m,2*π*n)
  have per (x) : i.toTestFace.map (x+v) = i.toTestFace.map x :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ x m n
  have tr : i.tube (r,q) = i.tube (r,p) := by
    change q = p + v at e
    rw [e]
    simp only [tube,ray,per,i.per v per]
  have eh : i.closestHeight Φ p s = i.closestHeight Φ q s := i.closest_descends Φ s p q same
  rw [tr,← eh]
  exact interior_subset (inc (show (p,s,r) ∈ U ×ˢ V from ⟨su hp,sr⟩))

end PlasmaLean.Circular.Construction.Flow.Persist
