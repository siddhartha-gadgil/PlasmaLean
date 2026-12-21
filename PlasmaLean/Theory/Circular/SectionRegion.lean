/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Section regions and their boundaries in local coordinates -/

@[expose] public section
namespace PlasmaLean.Circular
open Set Filter
open scoped Topology


/-- The intersection test needs connectedness of the region and its boundary.
No differentiability or convexity of the boundary is required. -/
structure SectionRegion (K : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact K
  connected : IsPreconnected K
  boundary : IsPreconnected (frontier K)
  around : K ∈ 𝓝 0

variable {K : Set (ℝ × ℝ)} (h : SectionRegion K) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))

include h in
theorem SectionRegion.frontier_image (sub : K ⊆ e.source) :
    frontier (e '' K) = e '' frontier K := by
  have cl := (h.compact.image_of_continuousOn (e.continuousOn.mono sub)).isClosed
  rw [frontier,cl.closure_eq,frontier,h.compact.isClosed.closure_eq]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨hx,fun hi => hn ?_⟩,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds (sub hx)
      (mem_interior_iff_mem_nhds.mp hi))
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨mem_image_of_mem e hx,fun hi => hn ?_⟩
    have hh := e.symm.image_mem_nhds (e.map_source (sub hx))
      (mem_interior_iff_mem_nhds.mp hi)
    rw [e.left_inv (sub hx)] at hh
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset hh
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rwa [e.left_inv (sub hz)]

include h in
theorem SectionRegion.image (sub : K ⊆ e.source) (zero : e 0 = 0) :
    SectionRegion (e '' K) := by
  have c := e.continuousOn.mono sub
  refine ⟨h.compact.image_of_continuousOn c,h.connected.image e c,?_,?_⟩
  · rw [h.frontier_image e sub]
    exact h.boundary.image e (c.mono h.compact.isClosed.frontier_subset)
  · simpa only [zero] using e.image_mem_nhds (sub (mem_of_mem_nhds h.around)) h.around

end PlasmaLean.Circular
