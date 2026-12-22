/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCompactBand
public import PlasmaLean.Design.CircularWallPasting
public import PlasmaLean.Design.CircularWallSlide

/-! # A controlled ambient extension for continuous normal graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i : CurvedFace)

theorem identical_ray {p q : Plane} (eq : i.toTestFace.map p = i.toTestFace.map q) (r : ℝ) :
    i.tube (r,p) = i.tube (r,q) := by
  obtain ⟨m,n,h⟩ := i.emb.injective p q eq
  let v : Plane := (2*π*m,2*π*n)
  have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  change q = p+v at h
  rw [h]
  simp only [tube,ray,per,i.per v per]

theorem extend_graph {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : Label, Continuous v → i.Descends v → (∀ q, |v q| < d) →
    ∃ Φ : Space ≃ₜ Space, (∀ q, Φ (i.toTestFace.map q) = i.tube (v q,q)) ∧
      (∀ x ∉ Ω, Φ x = x) ∧ ∀ ε : ℝ, 0 < ε → (∀ q, |v q| < ε) →
      ∀ x, dist (Φ x) x < ε := by
  obtain ⟨a,pa,sep⟩ := i.unique_band
  obtain ⟨b,pb,inside⟩ := i.small_strip op sub
  obtain ⟨d,pd,da,inter⟩ := i.band_interior pa
  refine ⟨min d b,lt_min pd pb,?_⟩
  intro v cv desc small
  let c := min d b
  have pc : 0 < c := lt_min pd pb
  have ca : c ≤ a := (min_le_left _ _).trans da
  let G := fun p : BoxPoint => i.tube (ramp c (v p.2) p.1,p.2)
  have cf := (i.tube_analytic i.normal_analytic).continuous
  have cg : Continuous G := by
    have cc := cv.comp (continuous_snd (X := ℝ))
    apply cf.comp (f := fun p : BoxPoint => (ramp c (v p.2) p.1,p.2))
    exact (continuous_fst.add ((continuous_const.max (continuous_const.sub
      (continuous_fst.abs.div_const c))).mul cc)).prodMk continuous_snd
  have band (q : Plane) := ramp_image pc (small q) ca
  have stays (q : Plane) {r : ℝ} (hr : r ∈ Icc (-a) a) : |ramp c (v q) r| ≤ a :=
    abs_le.mpr (show ramp c (v q) r ∈ Icc (-a) a by
      rw [← band q]; exact mem_image_of_mem _ hr)
  have same (p) (hp : p ∈ cellBand a) (q) (hq : q ∈ cellBand a) :
      i.tube p = i.tube q ↔ G p = G q := by
    constructor
    · intro h
      obtain ⟨e,f⟩ := sep _ _ (abs_le.mpr hp.1) (abs_le.mpr hq.1) _ _ h
      unfold G
      rw [e,desc _ _ f]
      exact i.identical_ray f _
    · intro h
      obtain ⟨e,f⟩ := sep _ _ (stays _ hp.1) (stays _ hq.1) _ _ h
      rw [desc _ _ f] at e
      have eq := (ramp_strict pc (small q.2)).injective e
      change i.tube (p.1,p.2) = i.tube (q.1,q.2)
      rw [eq]
      exact i.identical_ray f _
  have onto : i.tube '' cellBand a = G '' cellBand a := by
    apply Subset.antisymm
    · rintro _ ⟨⟨r,q⟩,⟨hr,hq⟩,rfl⟩
      obtain ⟨s,hs,eq⟩ := (show r ∈ ramp c (v q) '' Icc (-a) a by rw [band]; exact hr)
      exact ⟨(s,q),⟨hs,hq⟩,by simp only [G,eq]⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨(_,p.2),⟨abs_le.mp (stays _ hp.1),hp.2⟩,rfl⟩
  have fixed (p : BoxPoint) (h : c ≤ |p.1|) : G p = i.tube p := by
    unfold G
    rw [ramp_off pc h]
  obtain ⟨Φ,act,off⟩ := paste_homeo (compact_cellBand a) cf cg same onto (by
    intro p _ h
    exact fixed p (le_of_not_ge fun u => h (inter _ (u.trans (min_le_left _ _)) _)))
  refine ⟨Φ,?_,?_,?_⟩
  · intro q
    obtain ⟨p,hp,ep⟩ := i.tube_cell 0 q
    have m : (0,p) ∈ cellBand a := ⟨⟨neg_nonpos.mpr pa.le,pa.le⟩,hp⟩
    have e : i.toTestFace.map p = i.toTestFace.map q := by simpa [tube,ray] using ep
    rw [show i.toTestFace.map q = i.tube (0,p) by simp [tube,ray,e],act _ m]
    simp only [G,ramp_zero pc,desc _ _ e]
    exact i.identical_ray e _
  · intro x hx
    by_cases h : x ∈ i.tube '' cellBand a
    · obtain ⟨p,hp,rfl⟩ := h
      exact (act _ hp).trans (fixed p (le_of_not_ge fun u =>
        hx (inside _ (u.trans (min_le_right _ _)) _)))
    exact off x h
  intro ε pe bound x
  by_cases h : x ∈ i.tube '' cellBand a
  · obtain ⟨⟨r,q⟩,hp,rfl⟩ := h
    rw [act _ hp]
    exact (i.tube_dist _ r q).trans_lt ((ramp_bound pc _ _).trans_lt (bound q))
  simpa [off x h] using pe

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
