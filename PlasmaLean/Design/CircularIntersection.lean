/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLocalReturn
public import PlasmaLean.Theory.Circular.SectionRegion
public import PlasmaLean.Theory.Circular.Boundary
public import PlasmaLean.Theory.Circular.FluxVolume

/-! # The local intersection property of the magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- One neighbourhood works simultaneously for all compact connected
regions around the axis with connected boundary. -/
theorem intersection (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ U ∈ 𝓝 (0:Plane), ∀ K ⊆ U, SectionRegion K →
      ∃ z ∈ frontier K, g.returnMap z ∈ frontier K := by
  obtain ⟨e,src,zero,eq⟩ := g.local_return hh hp
  have cw := weight_cont hh
  have hu : {z : Plane | 0 < 1+z.1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (continuous_const.add continuous_fst)).mem_nhds (by simp)
  have dp : ∀ᶠ z in 𝓝 (0:Plane), 0 < weight p z :=
    (cw.continuousAt hu).eventually (lt_mem_nhds (by rw [weight_axis hp]; norm_num))
  have r0 : g.returnMap 0 = 0 := (eq src).symm.trans zero
  have cr : Tendsto g.returnMap (𝓝 0) (𝓝 0) := by
    simpa only [r0] using (g.return_smooth hh hp 1).continuousAt.tendsto
  have good := inter_mem hu dp
  refine ⟨_,inter_mem (inter_mem (e.open_source.mem_nhds src) (g.weighted_det hh hp))
    (inter_mem good (cr.eventually good)),?_⟩
  intro K sub h
  have sk : K ⊆ e.source := fun _ hz => (sub hz).1.1
  have same : EqOn e g.returnMap K := eq.mono sk
  have hl : SectionRegion (g.returnMap '' K) := by
    rw [← same.image_eq]; exact h.image e sk zero
  have bound : frontier (g.returnMap '' K) = g.returnMap '' frontier K := by
    rw [← same.image_eq,h.frontier_image e sk]
    exact (same.mono h.compact.isClosed.frontier_subset).image_eq
  have w (z) (hz : z ∈ K ∪ g.returnMap '' K) : 0 < 1+z.1 ∧ 0 < weight p z := by
    rcases hz with hz|⟨x,hx,rfl⟩
    · exact (sub hz).2.1
    · exact (sub hx).2.2
  have inj : InjOn g.returnMap K := (e.injOn.mono sk).congr same
  have vol := flux_volume (d := weight p) h.compact inj (fun z hz => (w z hz).2)
    (fun z hz => (sub hz).1.2)
  by_contra! hn
  have dis : Disjoint (frontier K) (frontier (g.returnMap '' K)) := by
    rw [bound]
    exact Set.disjoint_left.mpr (by rintro _ hx ⟨y,hy,rfl⟩; exact hn y hy hx)
  rcases nested_of_disjoint h.compact hl.compact h.connected hl.connected
      h.boundary hl.boundary h.around hl.around dis with hk|hl'
  · exact flux_not_inside h.compact hl.compact ⟨0,mem_of_mem_nhds h.around⟩
      (cw.mono fun z hz => (w z (Or.inr hz)).1) (fun z hz => (w z (Or.inr hz)).2) vol hk
  · exact flux_not_inside hl.compact h.compact ⟨0,mem_of_mem_nhds hl.around⟩
      (cw.mono fun z hz => (w z (Or.inl hz)).1) (fun z hz => (w z (Or.inl hz)).2) vol.symm hl'

end PlasmaLean.Circular.Construction.Flow
