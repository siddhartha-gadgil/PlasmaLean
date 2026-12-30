/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalWitness

/-! # Differentiating the two pressure jumps in the pure normal directions -/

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

theorem Base.paths (base : Base i o U V K F G H) (lift : Deformation i o K L D) {l : ℝ}
    {μ p r s : ℝ} (pl : 0 < l) (ji : i.BaseJump l μ p r) (jo : o.BaseJump l μ r s)
    (ix : FaceVacuum i i.X) (iy : FaceVacuum i i.Y)
    (ox : FaceVacuum o o.X) (oy : FaceVacuum o o.Y) :
    ∃ A B C E : SurfacePair → VectorModes,
      ContDiffAt ℝ 1 A 0 ∧ ContDiffAt ℝ 1 B 0 ∧ ContDiffAt ℝ 1 C 0 ∧ ContDiffAt ℝ 1 E 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference i A B 0 ∧
      (spectralTrace (s := 18) (by norm_num)).Reference o C E 0 ∧
      (∀ d : SurfacePair,
        let y := spectral_shape i o base.oi base.oo base.dom.ci base.dom.co base.nest (le_refl 19) d
        (spectralTrace (s := 18) (by norm_num)).PressurePath i A B (fun t => t • d)
          (synthesis 19 d.1) y.innerSide.Y y.shell.Y ∧
        (spectralTrace (s := 18) (by norm_num)).PressurePath o C E (fun t => t • d)
          (synthesis 19 d.2) y.shell.Y y.outside.Y) ∧
      Ground i o D K L F G H A B C E := by
  obtain ⟨A,B,C,E,cA,cB,cC,cE,a0,b0,c0,e0,ground⟩ := base.traces lift
  have physical := ground.witnesses base lift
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
  refine ⟨A,B,C,E,cA,cB,cC,cE,?_,?_,?_,ground⟩
  · exact fun q => ⟨(a0 q).trans (fi q),(b0 q).trans (gi q)⟩
  · exact fun q => ⟨(c0 q).trans (go q),(e0 q).trans (ho q)⟩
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
  intro d
  let y := spectral_shape i o oi oo dom.ci dom.co nest (le_refl 19) d
  obtain ⟨w,wi',ws',wo'⟩ := spectral_shape_matched i o oi oo dom.ci dom.co nest (le_refl 19) d
  have cd : ContDiff ℝ 2 (D d) := (c.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  constructor
  · intro q
    apply normal_material_pressure i ji pl ix iy f₁ f₂ fi gi (a0 q) (b0 q)
    · exact r₁.normal_material s₁ (weak_cross_core i o oi axis dom.ci) sep.symm
        w.innerData.datum y.innerSide.cy wi' cd f₁ (.inl fi) g₁ cf.regular.localRegular ii
        (fun x m => (vf x m).1) cA (σ := ContinuousLinearMap.fst ℝ _ _)
        (physical.mono fun _ m => m.1) (tr₁ d) q (a0 q)
    · exact r₂.normal_material s₂ wi sep.symm w.shellData.datum y.shell.cy ws' cd f₂
        (.inr gi) g₂ cg.regular.localRegular io (fun x m => (vg x m).1)
        cB (σ := ContinuousLinearMap.fst ℝ _ _) (physical.mono fun _ m => m.2.1) (tr₁ d) q (b0 q)
  · intro q
    apply normal_material_pressure o jo pl ox oy f₃ f₄ go ho (c0 q) (e0 q)
    · exact r₂.normal_material s₃ wo sep w.shellData.datum y.shell.cy ws' cd f₃
        (.inl go) g₃ cg.regular.localRegular oi' (fun x m => (vg x m).1)
        cC (σ := ContinuousLinearMap.snd ℝ _ _) (physical.mono fun _ m => m.2.2.1) (tr₂ d) q (c0 q)
    · exact r₃.normal_material s₄ (weak_cross_exterior o i oo ax dom.co) sep
        w.outerData.datum y.outside.cy wo' cd f₄ (.inr ho) g₄ ch.regular.localRegular oo'
        (fun x m => (vh x m).1) cE (σ := ContinuousLinearMap.snd ℝ _ _)
        (physical.mono fun _ m => m.2.2.2) (tr₂ d) q (e0 q)



end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
