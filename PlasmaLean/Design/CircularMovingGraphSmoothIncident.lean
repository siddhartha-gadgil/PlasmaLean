/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveResponse

/-! # Joint differentiability of the fixed incident trace maps -/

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

open Metric

theorem smooth_incident_graphs (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space} (ci' : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} (l : ℝ) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y)
    (strong : ∀ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L → L ⊆ interior K →
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) →
      (∀ x y, y ∉ L → D x y = 0) → ShiftEnergy i o 19 D L →
      ∀ w₁ w₂ w₃, Responds D (core i.R i.z) F w₁ →
        Responds D (core o.R o.z \ core i.R i.z) G w₂ → Responds D (core o.R o.z)ᶜ H w₃ →
        RegularResponse D (core i.R i.z) F i ∧
        RegularResponse D (core o.R o.z \ core i.R i.z) G i ∧
        RegularResponse D (core o.R o.z \ core i.R i.z) G o ∧
        RegularResponse D (core o.R o.z)ᶜ H o) :
    ∃ A B C D : SurfacePair → VectorModes,
      ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧ ContDiffAt ℝ 1 C 0 ∧ ContDiffAt ℝ 1 D 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference i A B 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C D 0 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair),
        i.OnGraphs o l (l • j) (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => vectorEval (s := 18) (by norm_num) q (A x))
          (fun q => vectorEval (s := 18) (by norm_num) q (B x))
          (fun q => vectorEval (s := 18) (by norm_num) q (C x))
          (fun q => vectorEval (s := 18) (by norm_num) q (D x)) := by
  obtain ⟨D,L,cp,sub,_,c,fix,shift,r₁,r₂,r₃,_,_,_,_,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_classical i o (s := 19) le_rfl pi po dom oi oo nest inside cf.regular cg.regular
      ch.regular vf vg vh fi gi go ho
  have prim := eventual_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    (H := I) ⟨interior K,isOpen_interior,inter_subset_right.trans sub,
      ci',fun y m => (vi y m).1⟩
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  have ax := nest (subset_closure axis)
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis dom.ci dom.co nest
  obtain ⟨s₁,s₂,s₃,s₄⟩ := strong D L cp sub c fix shift _ _ _ r₁ r₂ r₃
  obtain ⟨g₁,g₂,g₃,g₄⟩ := stack_face_rules i o oi oo dom.ci dom.co nest
  have mi : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have mo : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have inn := (mi.trans nest).trans subset_closure
  have off (j : CurvedFace) : range j.toTestFace.map ⊆ (core j.R j.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  obtain ⟨A,cA,a0,eA⟩ := s₁.trace D (weak_cross_core i o oi axis dom.ci) sep.symm pi (.inl fi)
    g₁ cf.regular.localRegular (subset_inter mi (inn.trans inside)) (fun x m => (vf x m).1)
    (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨B,cB,b0,eB⟩ := s₂.trace D wi sep.symm pi (.inr gi) g₂ cg.regular.localRegular
    (fun _ m => ⟨⟨inn m,off i m⟩,inside (inn m)⟩) (fun x m => (vg x m).1)
    (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨C,cC,c0,eC⟩ := s₃.trace D wo sep po (.inl go) g₃ cg.regular.localRegular
    (fun _ m => ⟨⟨mo m,fun z => off o m (dom.nested z)⟩,inside (mo m)⟩)
    (fun x m => (vg x m).1) (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨E,cE,e0,eE⟩ := s₄.trace D (weak_cross_exterior o i oo ax dom.co) sep po (.inr ho)
    g₄ ch.regular.localRegular (subset_inter (off o) (mo.trans inside)) (fun x m => (vh x m).1)
    (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨A,B,C,E,cA,cB,cC,cE,fun y => ⟨(a0 y).trans (fi y),(b0 y).trans (gi y)⟩,
    fun y => ⟨(c0 y).trans (go y),(e0 y).trans (ho y)⟩,?_⟩
  filter_upwards [ev,prim,eA,eB,eC,eE] with x ex pr uA uB uC uE
  obtain ⟨Ψ,mov,h,⟨u,v,w,hu,hv,sol,_,S,P,Q,H',cs,win,inc,sk,p,q,r,ti,tj,tk,tl⟩,
    ci,co,ei,eo,dm,nested,_⟩ := ex
  have mi' : movedPoint Ψ i = Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) := by
    exact (show movedPoint Ψ i = _ from funext ci).trans (i.chart_eq pi _)
  have mo' : movedPoint Ψ o = Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) := by
    exact (show movedPoint Ψ o = _ from funext co).trans (o.chart_eq po _)
  rw [ei,eo] at nested
  have vac := h.local_vacuum i o dm oo mi' mo' ei eo inc p q r ti tj tk tl
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov h
  have sk' : interior S ⊆ interior K := interior_subset.trans sk
  have result := relative_realization D o oo dom.co dom.oo h cp fix mov sol win inc a ma base r
    ((ci'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono sk')
    (fun y m => (vi y (sk' m.2)).2) cz kz dz
  rw [image_compl_eq Ψ.bijective,eo] at result
  obtain ⟨g,m,e⟩ := result
  have si : range (movedPoint Ψ i) ⊆ interior S := by
    rintro _ ⟨y,rfl⟩
    apply inc
    rw [← Ψ.image_closure]
    exact mem_image_of_mem Ψ (inn (mem_range_self y))
  have so : range (movedPoint Ψ o) ⊆ interior S := by
    rintro _ ⟨y,rfl⟩
    apply inc
    rw [← Ψ.image_closure]
    exact mem_image_of_mem Ψ (mo (mem_range_self y))
  have ea := funext (uA u hu Ψ S P h p si (funext ci) ti)
  have eb := funext (uB v hv Ψ S Q h q si (funext ci) tj)
  have ec := funext (uC v hv Ψ S Q h q so (funext co) tk)
  have ed := funext (uE w sol Ψ S H' h r so (funext co) tl)
  have trace := vac.toTrace sk nested zero_lt_one j g m (fun y hy => by
    rw [agree]
    exact e _ (vac.dom.outside (mem_range_self y)).2)
  obtain ⟨tr,er,ez,et,ew⟩ := trace
  rw [ea,eb,ec,ed,mi',mo']
  apply scale_graphs
  have aux : i.OnGraphs o 1 j (synthesis 19 x.1) (synthesis 19 x.2)
      (fun y => (1:ℝ)⁻¹ • P (Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) y))
      (fun y => (1:ℝ)⁻¹ • Q (Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) y))
      (fun y => (1:ℝ)⁻¹ • Q (Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) y))
      (fun y => (1:ℝ)⁻¹ • H' (Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) y)) :=
    ⟨tr,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩
  simpa only [inv_one,one_smul] using aux

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
