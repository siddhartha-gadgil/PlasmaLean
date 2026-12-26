/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTransportFlux

/-! # Weak tangency from local vacuum data -/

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
open AmbientShift Fields.QSRank
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L : Set Space} {B : Space → Space}
    {t : X} {Ψ : Space ≃ₜ Space} {φ : Space → ℝ}


theorem LocalRegular.flux_test {C K : Set Space} (h : LocalRegular C K B)
    (closed : IsClosed C) (inc : U ⊆ C) (mu : MeasurableSet U)
    (div : ∀ x ∈ U ∩ K, fieldDiv B x = 0)
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (sub : tsupport φ ⊆ K) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      (∫ x in U, ⟪B x,gradient φ x⟫) = (∫ x in U, fieldDiv Y x) ∧
      ∀ i : CurvedFace, range i.toTestFace.map ⊆ C →
        (∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0) →
        (∫ q, SmoothBoundary.flux i Y q ∂cellMeasure) = 0 := by
  obtain ⟨V,cv,_,eq⟩ := (h.mono sub).extend closed k.isCompact
  have a : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have b : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  refine ⟨φ • V,a.smul b,k.smul_right,?_,?_⟩
  · apply setIntegral_congr_fun mu
    intro x hx
    change ⟪B x,gradient φ x⟫ = _
    rw [show φ • V = fun y => φ y • V y from rfl,
      fieldDiv_smul (a.differentiable one_ne_zero x) (b.differentiable one_ne_zero x),
      QSRank.along,real_inner_comm,inner_gradient_left]
    by_cases m : x ∈ tsupport φ
    · have e := eq x ⟨inc hx,m⟩
      rw [e.self_of_nhds,fieldDiv,e.fderiv_eq,← fieldDiv,div x ⟨hx,sub m⟩,mul_zero,add_zero]
    have e := notMem_tsupport_iff_eventuallyEq.mp m
    simp [e.fderiv_eq,image_eq_zero_of_notMem_tsupport m,Pi.zero_def]
  · intro i ran tan
    apply integral_eq_zero_of_ae
    filter_upwards with q
    change i.area q * ⟪φ (i.toTestFace.map q) • V (i.toTestFace.map q),i.N q⟫ = 0
    rw [real_inner_smul_left]
    by_cases m : i.toTestFace.map q ∈ tsupport φ
    · rw [(eq _ ⟨ran (mem_range_self q),m⟩).self_of_nhds,tan,mul_zero,mul_zero]
    rw [image_eq_zero_of_notMem_tsupport m,zero_mul,mul_zero]


def NoFlux (U K : Set Space) (B : Space → Space) :=
  ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ K →
    (∫ x in U, ⟪B x,gradient φ x⟫) = 0

theorem stack_no_flux (i o : CurvedFace) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F G H : Space → Space}
    (cf : LocalRegular (closure (core i.R i.z)) (interior K) F)
    (cg : LocalRegular (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : LocalRegular (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    NoFlux (core i.R i.z) (interior K) F ∧
    NoFlux (core o.R o.z \ core i.R i.z) (interior K) G ∧
    NoFlux (core o.R o.z)ᶜ (interior K) H := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have ei : range i.toTestFace.map ⊆ (core i.R i.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  have eo : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  refine ⟨?_,?_,?_⟩
  · intro f c k sub
    obtain ⟨Y,d,_,e,tan⟩ := cf.flux_test isClosed_closure subset_closure dom.oi.measurableSet
      (fun x h => (vf x h).2) c k sub
    rw [e,core_gauss i oi axis dom.ci d,tan i ri (fun q => by rw [fi,← i.components.1,i.normal]),neg_zero]
  · intro f c k sub
    obtain ⟨Y,d,_,e,tan⟩ := cg.flux_test (U := core o.R o.z \ core i.R i.z) (isClosed_closure.sdiff dom.oi)
      (fun _ h => ⟨subset_closure h.1,h.2⟩) (dom.oo.measurableSet.diff dom.oi.measurableSet)
      (fun x h => (vg x h).2) c k sub
    rw [e,shell_gauss i o oi oo dom.ci dom.co axis nest d,
      tan i (fun _ m => ⟨subset_closure (nest (ri m)),ei m⟩)
        (fun q => by rw [gi,← i.components.2,i.normal]),
      tan o (fun _ m => ⟨ro m,fun h => eo m (nest (subset_closure h))⟩)
        (fun q => by rw [go,← o.components.1,o.normal]),sub_zero]
  · intro f c k sub
    obtain ⟨Y,d,hk,e,tan⟩ := ch.flux_test dom.oo.isClosed_compl Subset.rfl
      dom.oo.measurableSet.compl (fun x h => (vh x h).2) c k sub
    rw [e,exterior_gauss o oo (nest (subset_closure axis)) dom.co d hk,
      tan o eo (fun q => by rw [ho,← o.components.2,o.normal])]

open scoped ShapeCoefficient

theorem NoFlux.transport {C K : Set Space} (r : NoFlux U K B)
    (cb : LocalRegular C K B) (inc : closure U ⊆ C)
    (mu : MeasurableSet U) (e : ∀ y, Ψ y = y + D t y) (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    {M : ShapeCoefficient} (em : ∀ y, M y = metric D t y)
    (fix : ∀ y, y ∉ K → D t y = 0)
    {v : gradientSpace U} (sol : WeakCorrection D U B t v) :
    NoFlux (Ψ '' U) K (transported Ψ (B + v.val)) := by
  intro f c k sub
  have sp : tsupport (f ∘ Ψ) ⊆ K := by
    have h : tsupport (f ∘ Ψ) ⊆ Ψ ⁻¹' tsupport f :=
      closure_minimal (fun _ m => subset_tsupport f m) ((isClosed_tsupport _).preimage Ψ.continuous)
    intro x hx
    by_contra m
    have a : Ψ x ∈ K := sub (h hx)
    rw [e,fix x m,add_zero] at a
    exact m a
  obtain ⟨Ω,_,sb,reg⟩ := cb
  have b := reg.continuousOn.mono ((inter_subset_inter inc sp).trans sb)
  rw [total_flux D e p inv mu b em c k sol]
  exact r _ (c.comp p) (k.comp_homeomorph Ψ) sp

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
