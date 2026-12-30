/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodWitness

/-! # Fixed incident paths with the meridional periods retained -/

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

namespace PeriodAudit

theorem incident_pressure_paths (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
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
    {μ p r s : ℝ} (pl : 0 < l) (ji : i.BaseJump l μ p r) (jo : o.BaseJump l μ r s)
    (ix : FaceVacuum i i.X) (iy : FaceVacuum i i.Y)
    (ox : FaceVacuum o o.X) (oy : FaceVacuum o o.Y) :
    ∃ A B C D : SurfacePair → VectorModes,
      ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧ ContDiffAt ℝ 1 C 0 ∧ ContDiffAt ℝ 1 D 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference i A B 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C D 0 ∧
      (∀ d : SurfacePair,
        let y := spectral_shape i o oi oo dom.ci dom.co nest (le_refl 19) d
        (spectralTrace (s := 18) (by norm_num)).PressurePath i A B (fun t => t • d)
          (synthesis 19 d.1) y.innerSide.Y y.shell.Y ∧
        (spectralTrace (s := 18) (by norm_num)).PressurePath o C D (fun t => t • d)
          (synthesis 19 d.2) y.shell.Y y.outside.Y) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair),
        (i.OnGraphs o l (l • j) (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => vectorEval (s := 18) (by norm_num) q (A x))
          (fun q => vectorEval (s := 18) (by norm_num) q (B x))
          (fun q => vectorEval (s := 18) (by norm_num) q (C x))
          (fun q => vectorEval (s := 18) (by norm_num) q (D x))) ∧
        (∀ φ, tracePeriod i l (x.1,A x) φ = Stress.meridional i.toTestFace.map (l • F) φ) ∧
        (∀ φ, tracePeriod i l (x.1,B x) φ = Stress.meridional i.toTestFace.map (l • G) φ) ∧
        (∀ φ, tracePeriod o l (x.2,C x) φ = Stress.meridional o.toTestFace.map (l • G) φ) := by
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
  have incl : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
    closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff dom.oi)
  obtain ⟨f,mf⟩ := reference_support cf (Subset.refl _) sub cp
  obtain ⟨g,mg⟩ := reference_support cg incl sub cp
  obtain ⟨h,mh⟩ := reference_support ch dom.oo.isClosed_compl.closure_eq.subset sub cp
  obtain ⟨s₁,s₂,s₃,s₄⟩ := shift.regular_stack cp c fix oi oo nest f g h mf mg mh r₁ r₂ r₃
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
  have physical : ∀ᶠ x in 𝓝 (0 : SurfacePair),
      TraceWitness D (core i.R i.z) F i A x x.1 ∧
      TraceWitness D (core o.R o.z \ core i.R i.z) G i B x x.1 ∧
      TraceWitness D (core o.R o.z \ core i.R i.z) G o C x x.2 ∧
      TraceWitness D (core o.R o.z)ᶜ H o E x x.2 ∧
      i.OnGraphs o l (l • j) (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => vectorEval (s := 18) (by norm_num) q (A x))
          (fun q => vectorEval (s := 18) (by norm_num) q (B x))
          (fun q => vectorEval (s := 18) (by norm_num) q (C x))
          (fun q => vectorEval (s := 18) (by norm_num) q (E x)) := by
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
    refine ⟨⟨u,Ψ,P,S,hu,h,p,si,funext ci,congrFun ea⟩,
      ⟨v,Ψ,Q,S,hv,h,q,si,funext ci,congrFun eb⟩,
      ⟨v,Ψ,Q,S,hv,h,q,so,funext co,congrFun ec⟩,
      ⟨w,Ψ,H',S,sol,h,r,so,funext co,congrFun ed⟩,?_⟩
    rw [ea,eb,ec,ed,mi',mo']
    apply scale_graphs
    have aux : i.OnGraphs o 1 j (synthesis 19 x.1) (synthesis 19 x.2)
        (fun y => (1:ℝ)⁻¹ • P (Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) y))
        (fun y => (1:ℝ)⁻¹ • Q (Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) y))
        (fun y => (1:ℝ)⁻¹ • Q (Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) y))
        (fun y => (1:ℝ)⁻¹ • H' (Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) y)) :=
      ⟨tr,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩
    simpa only [inv_one,one_smul] using aux
  refine ⟨A,B,C,E,cA,cB,cC,cE,fun y => ⟨(a0 y).trans (fi y),(b0 y).trans (gi y)⟩,
    fun y => ⟨(c0 y).trans (go y),(e0 y).trans (ho y)⟩,?_,?_⟩
  have di := ray_motion i D (ContinuousLinearMap.fst ℝ _ _) (by
    filter_upwards [ev] with x hx q
    obtain ⟨Ψ,mov,_,_,hi,_⟩ := hx
    exact (mov _).symm.trans (hi q))
  have do' := ray_motion o D (ContinuousLinearMap.snd ℝ _ _) (by
    filter_upwards [ev] with x hx q
    obtain ⟨Ψ,mov,_,_,_,ho',_⟩ := hx
    exact (mov _).symm.trans (ho' q))
  have ii := subset_inter mi (inn.trans inside)
  have io : range i.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
    fun _ m => ⟨⟨inn m,off i m⟩,inside (inn m)⟩
  have oi' : range o.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
    fun _ m => ⟨⟨mo m,fun z => off o m (dom.nested z)⟩,inside (mo m)⟩
  have oo' := subset_inter (off o) (mo.trans inside)
  have near : closure (core o.R o.z) \ core i.R i.z ⊆ closure (core o.R o.z \ core i.R i.z) :=
    (shell_closed i o oi nest).symm.subset.trans (closure_mono interior_subset)
  have f₁ := cf.regular.localRegular.face_vacuum i ii mi vf
  have f₂ := cg.regular.localRegular.face_vacuum i io ((io.trans inter_subset_left).trans near) vg
  have f₃ := cg.regular.localRegular.face_vacuum o oi' ((oi'.trans inter_subset_left).trans near) vg
  have f₄ := ch.regular.localRegular.face_vacuum o oo' ((off o).trans subset_closure) vh
  swap
  · have sm := dom.oo.measurableSet.diff dom.oi.measurableSet
    have : IsFiniteMeasure (volume.restrict (core i.R i.z)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono subset_closure).trans_lt dom.ci.measure_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (core o.R o.z \ core i.R i.z)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono (sdiff_subset.trans subset_closure)).trans_lt dom.co.measure_lt_top⟩
    obtain ⟨u,ou,su,cu⟩ := cf.regular
    obtain ⟨v,ov,sv,cv⟩ := cg.regular
    obtain ⟨ai,ao⟩ := shell_sides i o oi oo nest
    have ii := subset_inter mi (inn.trans inside)
    have io : range i.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
      fun _ m => ⟨⟨inn m,off i m⟩,inside (inn m)⟩
    have oi' : range o.toTestFace.map ⊆ (closure (core o.R o.z) \ core i.R i.z) ∩ interior K :=
      fun _ m => ⟨⟨mo m,fun z => off o m (dom.nested z)⟩,inside (mo m)⟩
    filter_upwards [physical] with x hx
    exact ⟨hx.2.2.2.2,
      on_trace (has_side i oi) dom.oi.measurableSet hx.1 ou (ii.trans su) (cu.of_le (by norm_num)) l,
      on_trace ai sm hx.2.1 ov (io.trans sv) (cv.of_le (by norm_num)) l,
      on_trace ao sm hx.2.2.1 ov (oi'.trans sv) (cv.of_le (by norm_num)) l⟩
  intro d
  let y := spectral_shape i o oi oo dom.ci dom.co nest (le_refl 19) d
  obtain ⟨w,wi',ws',wo'⟩ := spectral_shape_matched i o oi oo dom.ci dom.co nest (le_refl 19) d
  have cd : ContDiff ℝ 2 (D d) := (c.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  constructor
  · intro q
    apply material_pressure i ji pl ix iy f₁ f₂ fi gi (a0 q) (b0 q)
    · exact r₁.realized_material s₁ (weak_cross_core i o oi axis dom.ci) sep.symm
        w.innerData.datum y.innerSide.cy wi' cd f₁ pi (.inl fi) g₁ cf.regular.localRegular ii
        (fun x m => (vf x m).1) cA (σ := ContinuousLinearMap.fst ℝ _ _)
        (physical.mono fun _ m => m.1) (di d) q (a0 q)
    · exact r₂.realized_material s₂ wi sep.symm w.shellData.datum y.shell.cy ws' cd f₂
        pi (.inr gi) g₂ cg.regular.localRegular io (fun x m => (vg x m).1)
        cB (σ := ContinuousLinearMap.fst ℝ _ _) (physical.mono fun _ m => m.2.1) (di d) q (b0 q)
  · intro q
    apply material_pressure o jo pl ox oy f₃ f₄ go ho (c0 q) (e0 q)
    · exact r₂.realized_material s₃ wo sep w.shellData.datum y.shell.cy ws' cd f₃
        po (.inl go) g₃ cg.regular.localRegular oi' (fun x m => (vg x m).1)
        cC (σ := ContinuousLinearMap.snd ℝ _ _) (physical.mono fun _ m => m.2.2.1) (do' d) q (c0 q)
    · exact r₃.realized_material s₄ (weak_cross_exterior o i oo ax dom.co) sep
        w.outerData.datum y.outside.cy wo' cd f₄ po (.inr ho) g₄ ch.regular.localRegular oo'
        (fun x m => (vh x m).1) cE (σ := ContinuousLinearMap.snd ℝ _ _)
        (physical.mono fun _ m => m.2.2.2.1) (do' d) q (e0 q)

end PeriodAudit
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
