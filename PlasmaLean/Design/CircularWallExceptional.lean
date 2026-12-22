/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Exceptional sets of a normal graph and collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology

theorem graph_range_null {f : Plane → Space} (df : Differentiable ℝ f) :
    volume (range f) = 0 := by
  obtain ⟨e,pres⟩ := box_equiv
  have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (volume : Measure BoxPoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have dz : DifferentiableOn ℝ (e.symm ∘ f ∘ (Prod.snd : BoxPoint → Plane))
      ({(0:ℝ)} ×ˢ univ) :=
    (e.symm.differentiable.comp (df.comp differentiable_snd)).differentiableOn
  have null := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume dz
    (by rw [Measure.volume_eq_prod ℝ Plane,Measure.prod_prod,measure_singleton,zero_mul])
  rw [← pres.map_eq,emb.map_apply]
  apply measure_mono_null _ null
  rintro x ⟨q,hq⟩
  exact ⟨(0,q),⟨rfl,trivial⟩,by simp [hq]⟩

theorem CurvedFace.exceptional (i : CurvedFace) {d : ℝ} (_pd : 0 < d)
    {v : Label} (cv : ContDiff ℝ 1 v) :
    ∀ᵐ y ∂volume, y ∉ range i.toTestFace.map ∧ y ∉ range (fun q => i.tube (v q,q)) ∧
      (y ∈ i.tube '' (Ioo (-d) d ×ˢ univ) →
        ∃ q ∈ angularOpen, ∃ r ∈ Ioo (-d) d, i.tube (r,q) = y) := by
  have ct : ContDiff ℝ 1 i.tube := (i.tube_analytic i.normal_analytic).contDiff
  have vg : volume (range (fun q => i.tube (v q,q))) = 0 :=
    graph_range_null (ct.comp (cv.prodMk contDiff_id)).differentiable_one
  let P := fun p : BoxPoint => i.tube (p.1-d,p.2)
  have cp : ContDiff ℝ 1 P :=
    ct.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have seam := seam_null (P := P) (h := 2*d) (fun _ _ => cp.contDiffAt)
  have ae_notMem {s : Set Space} (h : volume s = 0) : ∀ᵐ y ∂volume, y ∉ s := by
    simpa [ae_iff] using h
  filter_upwards [ae_notMem i.torus_null,ae_notMem vg,seam] with y hy gy eq
  refine ⟨hy,gy,?_⟩
  rintro ⟨⟨r,q⟩,⟨hr,_⟩,ey⟩
  change r ∈ Ioo (-d) d at hr
  obtain ⟨p,hp,ep⟩ := i.tube_cell r q
  have hit : y ∈ P '' cutBox (2*d) := by
    refine ⟨(r+d,p),⟨⟨?_,?_⟩,hp⟩,?_⟩
    · change 0 ≤ r+d
      linarith [hr.1]
    · change r+d ≤ 2*d
      linarith [hr.2]
    · simpa [P] using ep.trans ey
  obtain ⟨⟨s,u⟩,⟨hs,hu⟩,e⟩ := (show y ∈ P '' openCell (2*d) from eq.mp hit)
  change s ∈ Ioo 0 (2*d) at hs
  exact ⟨u,hu,s-d,⟨by linarith [hs.1],by linarith [hs.2]⟩,e⟩

end PlasmaLean.Circular.Construction.Flow.Persist
