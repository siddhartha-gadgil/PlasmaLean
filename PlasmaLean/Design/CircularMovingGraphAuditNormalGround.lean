/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalClassical
public import PlasmaLean.Design.CircularMovingGraphAuditNormalTrace
public import PlasmaLean.Design.CircularMovingGraphIncidentPressure

/-! # Classical solutions with differentiable traces in the normal graph labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

def Ground (i o : CurvedFace) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (K L : Set Space) (F G H : Space → Space) (A B C E : SurfacePair → VectorModes) :=
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        RegularMove Φ ∧
        (∃ a b c, WeakCorrection D (core i.R i.z) F x a ∧
          WeakCorrection D (core o.R o.z \ core i.R i.z) G x b ∧
          WeakCorrection D (core o.R o.z)ᶜ H x c ∧
          WeakStack Φ i o K F G H a b c ∧
          ∃ (S : Set Space) (P Q R : Space → Space),
            IsCompact S ∧ L ⊆ interior S ∧ closure (Φ '' core o.R o.z) ⊆ interior S ∧ S ⊆ interior K ∧
            PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P ∧
            PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) Q ∧
            PhysicalRegion (Φ '' (core o.R o.z)ᶜ) S (transported Φ (H + c.val)) R ∧
            (∀ q, ⟪P (movedPoint Φ i q),movedNormal Φ i q⟫ = 0) ∧
            (∀ q, ⟪Q (movedPoint Φ i q),movedNormal Φ i q⟫ = 0) ∧
            (∀ q, ⟪Q (movedPoint Φ o q),movedNormal Φ o q⟫ = 0) ∧
            (∀ q, ⟪R (movedPoint Φ o q),movedNormal Φ o q⟫ = 0)
            ∧ (∀ q, vectorEval (s := 18) (by norm_num) q (A x) = P (movedPoint Φ i q))
            ∧ (∀ q, vectorEval (s := 18) (by norm_num) q (B x) = Q (movedPoint Φ i q))
            ∧ (∀ q, vectorEval (s := 18) (by norm_num) q (C x) = Q (movedPoint Φ o q))
            ∧ (∀ q, vectorEval (s := 18) (by norm_num) q (E x) = R (movedPoint Φ o q)))

theorem Base.traces (base : Base i o U V K F G H) (lift : Deformation i o K L D) :
    ∃ A B C E : SurfacePair → VectorModes, ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧
      ContDiffAt ℝ 1 C 0 ∧ ContDiffAt ℝ 1 E 0 ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (A 0) = F (i.toTestFace.map q)) ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (B 0) = G (i.toTestFace.map q)) ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (C 0) = G (o.toTestFace.map q)) ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (E 0) = H (o.toTestFace.map q)) ∧
      Ground i o D K L F G H A B C E := by
  have ev := base.classical lift
  obtain ⟨r₁,r₂,r₃⟩ := base.responses lift
  obtain ⟨dom,oi,oo,nest,inside,cf,cg,ch,vf,vg,vh,fi,gi,go,ho⟩ := base
  obtain ⟨cp,sub,c,fix,shift,tr₁,tr₂⟩ := lift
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
  obtain ⟨A,cA,a0,eA⟩ := s₁.normalTrace D (weak_cross_core i o oi axis dom.ci) sep.symm (.inl fi)
    g₁ cf.regular.localRegular (subset_inter mi (inn.trans inside)) (fun x m => (vf x m).1)
    (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨B,cB,b0,eB⟩ := s₂.normalTrace D wi sep.symm (.inr gi) g₂ cg.regular.localRegular
    (fun _ m => ⟨⟨inn m,off i m⟩,inside (inn m)⟩) (fun x m => (vg x m).1)
    (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨C,cC,c0,eC⟩ := s₃.normalTrace D wo sep (.inl go) g₃ cg.regular.localRegular
    (fun _ m => ⟨⟨mo m,fun z => off o m (dom.nested z)⟩,inside (mo m)⟩)
    (fun x m => (vg x m).1) (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨E,cE,e0,eE⟩ := s₄.normalTrace D (weak_cross_exterior o i oo ax dom.co) sep (.inr ho)
    g₄ ch.regular.localRegular (subset_inter (off o) (mo.trans inside)) (fun x m => (vh x m).1)
    (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨A,B,C,E,cA,cB,cC,cE,a0,b0,c0,e0,?_⟩
  unfold Ground
  filter_upwards [ev,eA,eB,eC,eE] with x ex uA uB uC uE
  obtain ⟨Φ,e,h,u,v,w,hu,hv,hw,weak,S,P,Q,R,cs,win,inc,sk,hp,hq,hr,ti,tu,tv,to'⟩ := ex
  have si : range (movedPoint Φ i) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    have m : i.toTestFace.map q ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr (mem_range_self _)
    exact inc (subset_closure (mem_image_of_mem Φ (nest m)))
  have so : range (movedPoint Φ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Φ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Φ (.inr (mem_range_self q))
  have ci : movedPoint Φ i = i.normalChart (synthesis 19 x.1) :=
    funext fun q => (e _).trans (by rw [tr₁]; rfl)
  have co : movedPoint Φ o = o.normalChart (synthesis 19 x.2) :=
    funext fun q => (e _).trans (by rw [tr₂]; rfl)
  exact ⟨Φ,e,h,u,v,w,hu,hv,hw,weak,S,P,Q,R,cs,win,inc,sk,hp,hq,hr,ti,tu,tv,to',
    uA _ hu _ _ _ h hp si ci ti,uB _ hv _ _ _ h hq si ci tu,
    uC _ hv _ _ _ h hq so co tv,uE _ hw _ _ _ h hr so co to'⟩


end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
