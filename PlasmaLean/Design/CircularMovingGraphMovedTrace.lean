/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedSurface

/-! # Scalar Cauchy data on a displaced face -/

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

open Fields.QSRank

variable (Ψ : Space ≃ₜ Space) (i : CurvedFace)

variable {Ψ} {K : Set Space} (h : RegularMove Ψ)

private theorem off_preimage (off : Disjoint K (range (movedPoint Ψ i))) :
    Disjoint (Ψ ⁻¹' K) (range i.toTestFace.map) := by
  rw [disjoint_left]
  rintro _ m ⟨q,rfl⟩
  exact disjoint_left.mp off m ⟨q,rfl⟩

private theorem off_comp {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (off : Disjoint (Ψ ⁻¹' K) (tsupport f)) :
    Disjoint K (tsupport (f ∘ Ψ.symm)) := by
  have sub : tsupport (f ∘ Ψ.symm) ⊆ Ψ.symm ⁻¹' tsupport f :=
    closure_minimal (fun _ m => subset_tsupport f m) ((isClosed_tsupport _).preimage Ψ.symm.continuous)
  exact disjoint_left.mpr fun x hx m => disjoint_left.mp off
    (show Ψ (Ψ.symm x) ∈ K by simpa) (sub m)

include h

theorem RegularMove.trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : n ≤ 15) {u : Plane → E} (c : ContDiff ℝ n u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q)
    (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ A : Space → E, ContDiff ℝ n A ∧ HasCompactSupport A ∧ Disjoint K (tsupport A) ∧
      ∀ q, A (movedPoint Ψ i q) = u q := by
  obtain ⟨A,ca,ka,da,e⟩ := i.trace_order_aux c per (ck.preimage Ψ.continuous) (off_preimage i off)
  refine ⟨A ∘ Ψ.symm,ca.comp (h.backward.of_le (by exact_mod_cast hn)),
    ka.comp_homeomorph Ψ.symm,off_comp da,fun q => ?_⟩
  simp [movedPoint,e]

theorem RegularMove.defining (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ d : Space → ℝ, ContDiff ℝ 8 d ∧ HasCompactSupport d ∧ Disjoint K (tsupport d) ∧
      ∀ q, d (movedPoint Ψ i q) = 0 ∧ gradient d (movedPoint Ψ i q) = movedNormal Ψ i q := by
  obtain ⟨u,cu,ku,du,eu⟩ := i.signed_defining (ck.preimage Ψ.continuous) (off_preimage i off)
  let f := u ∘ Ψ.symm
  have cf : ContDiff ℝ 8 f := cu.comp (h.backward.of_le (by norm_num))
  have ca : ContDiff ℝ (8 : ℕ) (fun q => ‖conormal Ψ i q‖⁻¹) :=
    (((h.conormal_smooth i).norm ℝ (h.conormal_ne i)).inv fun q =>
      norm_ne_zero_iff.mpr (h.conormal_ne i q)).of_le (by norm_num)
  obtain ⟨A,cA,_,_,ea⟩ := h.trace i (by norm_num) ca
    (fun p q e => by rw [conormal_descends Ψ i p q e]) ck off
  have sub : tsupport (f * A) ⊆ tsupport f := closure_mono (fun x hx =>
    fun he => hx (by simp [show f x = 0 from he]))
  refine ⟨f * A,cf.mul (by simpa using cA),(ku.comp_homeomorph Ψ.symm).mul_right,
    Disjoint.mono_right sub (off_comp du),fun q => ?_⟩
  have z : f (movedPoint Ψ i q) = 0 := by simp [f,movedPoint,(eu q).1]
  have g := gradient_transport (h.smooth.of_le (by norm_num)) h.invert
    (cf.of_le (by norm_num)) (i.toTestFace.map q)
  rw [show f ∘ Ψ = u from funext fun x => by simp [f],(eu q).2] at g
  refine ⟨by simp [z],?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [movedNormal,conormal,show _ = gradient f (movedPoint Ψ i q) from g,
    real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    fderiv_mul (cf.differentiable (by norm_num) _) (cA.differentiable (by norm_num) _),
    z,ea,zero_smul,zero_add,conormal,g]
  rfl

theorem RegularMove.point_smooth : ContDiff ℝ 9 (movedPoint Ψ i) :=
  (h.smooth.of_le (by norm_num : (9 : WithTop ℕ∞) ≤ 15)).comp i.ak.contDiff

theorem RegularMove.normal_trace {a b : Plane → ℝ}
    (ca : ContDiff ℝ 9 a) (cb : ContDiff ℝ 8 b)
    (pa : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → a p = a q)
    (pb : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → b p = b q)
    (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ u : Space → ℝ, ContDiff ℝ 8 u ∧ HasCompactSupport u ∧ Disjoint K (tsupport u) ∧
      ∀ q, u (movedPoint Ψ i q) = a q ∧
        ⟪gradient u (movedPoint Ψ i q),movedNormal Ψ i q⟫ = b q := by
  obtain ⟨A,cA,kA,dA,eA⟩ := h.trace i (n := 9) (by norm_num) (by norm_num; exact ca) pa ck off
  obtain ⟨d,cd,kd,dd,ed⟩ := h.defining i ck off
  have cG : ContDiff ℝ 8 (gradient A) := GraphJet.grad_reg (by norm_num; exact cA)
  let g := fun q => b q - ⟪gradient A (movedPoint Ψ i q),movedNormal Ψ i q⟫
  have cg : ContDiff ℝ 8 g := cb.sub ((cG.comp ((h.point_smooth i).of_le (by norm_num))).inner ℝ
    ((h.normal_smooth i).of_le (by norm_num)))
  have pg (p q) (e : i.toTestFace.map p = i.toTestFace.map q) : g p = g q := by
    simp only [g,movedPoint,e,pb _ _ e,movedNormal_descends Ψ i _ _ e]
  obtain ⟨G,c,k,r,t⟩ := h.trace i (n := 8) (by norm_num) (by norm_num; exact cg) pg ck off
  have sub : tsupport (A + d * G) ⊆ tsupport A ∪ tsupport d := by
    refine closure_minimal ?_ ((isClosed_tsupport A).union (isClosed_tsupport d))
    intro x hx
    by_contra m
    obtain ⟨m₁,m₂⟩ := not_or.mp m
    exact hx (by simp [image_eq_zero_of_notMem_tsupport m₁,image_eq_zero_of_notMem_tsupport m₂])
  refine ⟨A + d * G,(cA.of_le (by norm_num)).add (cd.mul (by simpa using c)),
    kA.add kd.mul_right,Disjoint.mono_right sub (disjoint_union_right.mpr ⟨dA,dd⟩),fun q => ?_⟩
  obtain ⟨z,n⟩ := ed q
  refine ⟨by simp [z,eA],?_⟩
  have nd : fderiv ℝ d (movedPoint Ψ i q) (movedNormal Ψ i q) = 1 := by
    rw [← inner_gradient_left,n,real_inner_self_eq_norm_sq,h.normal_unit i]
    norm_num
  have cg' : ContDiff ℝ 8 G := by simpa using c
  have prod : ContDiff ℝ 8 (d * G) := cd.mul cg'
  rw [inner_gradient_left,fderiv_add (cA.differentiable (by norm_num) _)
    (prod.differentiable (by norm_num) _),
    fderiv_mul (cd.differentiable (by norm_num) _) (cg'.differentiable (by norm_num) _),
    z,t,zero_smul,zero_add,add_apply,smul_apply,
    nd,smul_eq_mul,mul_one]
  simp [g,inner_gradient_left]

theorem RegularMove.harmonic_trace_two {a b : Plane → ℝ}
    (ca : ContDiff ℝ 9 a) (cb : ContDiff ℝ 8 b)
    (pa : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → a p = a q)
    (pb : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → b p = b q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ v : Space → ℝ, ContDiff ℝ 4 v ∧ HasCompactSupport v ∧ Disjoint K (tsupport v) ∧
      ∀ q, v (movedPoint Ψ i q) = a q ∧
        ⟪gradient v (movedPoint Ψ i q),movedNormal Ψ i q⟫ = b q ∧
        fieldDiv (gradient v) (movedPoint Ψ i q) = 0 ∧
        fderiv ℝ (fieldDiv (gradient v)) (movedPoint Ψ i q) = 0 ∧
        fderiv ℝ (fderiv ℝ (fieldDiv (gradient v))) (movedPoint Ψ i q) = 0 := by
  obtain ⟨u,cu,ku,du,eu⟩ := h.normal_trace i ca cb pa pb ck off
  obtain ⟨d,cd,kd,dd,ed⟩ := h.defining i ck off
  obtain ⟨v,cv,ev,lv⟩ := GraphJet.correct_two cu cd
  have sub : tsupport v ⊆ tsupport u ∪ tsupport d := by
    refine closure_minimal ?_ ((isClosed_tsupport u).union (isClosed_tsupport d))
    intro x hx
    by_contra h
    obtain ⟨a0,d0⟩ := not_or.mp h
    exact hx ((ev x (image_eq_zero_of_notMem_tsupport d0)).1.trans
      (image_eq_zero_of_notMem_tsupport a0))
  refine ⟨v,cv,(ku.union kd).of_isClosed_subset (isClosed_tsupport _) sub,
    Disjoint.mono_right sub (disjoint_union_right.mpr ⟨du,dd⟩),fun q => ?_⟩
  obtain ⟨z,n⟩ := ed q
  obtain ⟨e,g⟩ := ev _ z
  have h := lv _ z (by rw [n,h.normal_unit i])
  exact ⟨e.trans (eu q).1,by rw [g,(eu q).2],h.zero,h.first,h.second⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
