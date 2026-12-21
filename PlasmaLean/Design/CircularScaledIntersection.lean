/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIntersection
public import PlasmaLean.Design.CircularAnnulus

/-! # Intersection in rescaled normal coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- Uniform in the region, even if its shape depends on the scale.
Only the values of the rescaled map on the boundary are needed. -/
theorem scaled_intersection (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (e : OpenPartialHomeomorph Plane Plane) (src : (0:Plane) ∈ e.source) (h0 : e 0 = 0)
    (S : Set Plane) (hs : IsCompact S) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ K ⊆ S, SectionRegion K → ∀ Y : Plane → Plane,
      (∀ z ∈ frontier K, e (g.returnMap (e.symm (s • z))) = s • Y z) →
      ∃ z ∈ frontier K, Y z ∈ frontier K := by
  obtain ⟨U,hu,hit⟩ := g.intersection hh hp
  have tgt : (0:Plane) ∈ e.target := h0 ▸ e.map_source src
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have c : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [iz] using (e.continuousAt_symm tgt).tendsto
  let V := e.target ∩ e.symm ⁻¹' U
  have hv : V ∈ 𝓝 (0:Plane) := inter_mem (e.open_target.mem_nhds tgt) (c hu)
  let m : ℝ × Plane → Plane := fun w => w.1 • w.2
  have cm : Continuous m := by unfold m; fun_prop
  have sub : {(0:ℝ)} ×ˢ S ⊆ m ⁻¹' interior V := by
    rintro ⟨s,z⟩ ⟨hs',_⟩
    change s = 0 at hs'
    change s • z ∈ interior V
    rw [hs',zero_smul]; exact mem_interior_iff_mem_nhds.mpr hv
  obtain ⟨a,b,ha,_,sa,sb,h⟩ := generalized_tube_lemma isCompact_singleton hs
    (isOpen_interior.preimage cm) sub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ha.mem_nhds (sa (mem_singleton _))),
    self_mem_nhdsWithin] with s hsa hn
  change s ≠ 0 at hn
  intro K ks hk Y eq
  let d : OpenPartialHomeomorph Plane Plane :=
    (Homeomorph.smulOfNeZero s hn : Plane ≃ₜ Plane).toOpenPartialHomeomorph
  have ds : K ⊆ d.source := subset_univ K
  have dz : d 0 = 0 := smul_zero s
  have sd : d '' K ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset (h (show (s,z) ∈ a ×ˢ b from ⟨hsa,sb (ks hz)⟩))
  have de : d '' K ⊆ e.symm.source := sd.trans inter_subset_left
  have hd := hk.image d ds dz
  have sk : e.symm '' (d '' K) ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (sd hx).2
  obtain ⟨x,hx,hy⟩ := hit _ sk (hd.image e.symm de iz)
  rw [hd.frontier_image e.symm de,hk.frontier_image d ds] at hx hy
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hy
  refine ⟨z,hz,?_⟩
  have hz' : d w = d (Y z) := by
    calc
      d w = e (e.symm (d w)) := (e.right_inv
        (de (mem_image_of_mem d (hk.compact.isClosed.frontier_subset hw)))).symm
      _ = d (Y z) := (congrArg e he).trans (eq z hz)
  have hy' : w = Y z := d.injOn (mem_univ _) (mem_univ _) hz'
  rwa [← hy']

/-- The size of a region can be controlled by its boundary alone. -/
theorem region_bound {K : Set Plane} (hk : SectionRegion K) {M : ℝ} (hm : 0 < M)
    (bound : ∀ z ∈ frontier K, ‖z‖ ≤ M) : K ⊆ Metric.closedBall 0 M := by
  obtain ⟨z,hz,top⟩ := hk.compact.exists_isMaxOn ⟨0,mem_of_mem_nhds hk.around⟩
    (continuous_norm.continuousOn)
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (top hw).trans
  by_contra! h
  have hi : z ∈ interior K := by
    by_contra hn
    exact h.not_ge (bound z ⟨subset_closure hz,hn⟩)
  have c : Continuous (fun t : ℝ => t • z) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 1) (𝓝 z) := by
    simpa using (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  obtain ⟨t,htk,ht1⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hi)).and
    self_mem_nhdsWithin).exists
  change 1 < t at ht1
  have le : ‖t • z‖ ≤ ‖z‖ := top htk
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)] at le
  exact (lt_mul_of_one_lt_left (hm.trans h) ht1).not_ge le

end PlasmaLean.Circular.Construction.Flow
