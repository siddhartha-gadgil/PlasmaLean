/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SectionRegion
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected

/-! # A forward invariant neighborhood inside a preserved section boundary -/

public section
namespace PlasmaLean.Circular
open Set
open scoped Topology

/-- The interior component of the fixed point is forward invariant. A
point within it cannot map to the boundary, since the boundary already
maps onto itself and the map is injective throughout the region. -/
theorem invariant_neighbourhood {K : Set (ℝ × ℝ)} (hk : SectionRegion K)
    {F : ℝ × ℝ → ℝ × ℝ} (cf : ContinuousOn F K) (inj : InjOn F K)
    (zero : F 0 = 0) (inv : F '' frontier K = frontier K) :
    ∃ U ∈ 𝓝 (0:ℝ × ℝ), U ⊆ K ∧ MapsTo F U U := by
  let U := connectedComponentIn (interior K) 0
  have nu : U ∈ 𝓝 0 := by
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (interior_mem_nhds.mpr hk.around)
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hr)
      ((convex_ball 0 r).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hr) sub)
  have ui : U ⊆ interior K := connectedComponentIn_subset _ _
  have uk := ui.trans interior_subset
  have p : IsPreconnected U := isPreconnected_connectedComponentIn
  have img := p.image F (cf.mono uk)
  have z : (0:ℝ × ℝ) ∈ F '' U := ⟨0,mem_of_mem_nhds nu,zero⟩
  have inside : F '' U ⊆ interior K := by
    apply img.subset_left_of_subset_union isOpen_interior hk.compact.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) _
      ⟨0,z,mem_interior_iff_mem_nhds.mpr hk.around⟩
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : F x ∈ K
    · left
      by_contra hn
      have hb : F x ∈ frontier K := ⟨subset_closure h,hn⟩
      obtain ⟨y,hy,e⟩ := (show F x ∈ F '' frontier K by rwa [inv])
      have he := inj (hk.compact.isClosed.frontier_subset hy) (uk hx) e
      exact hy.2 (he.symm ▸ ui hx)
    · exact Or.inr h
  exact ⟨U,nu,uk,mapsTo_iff_image_subset.mpr (img.subset_connectedComponentIn z inside)⟩

end PlasmaLean.Circular
