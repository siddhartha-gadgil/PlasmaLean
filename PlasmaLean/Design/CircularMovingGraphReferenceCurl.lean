/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackFlux

/-! # The reference contribution to curl tests -/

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


def faceCurl (i : CurvedFace) (B A : Space → Space) :=
  ∫ q, SmoothBoundary.flux i (fun y => cross (A y) (B y)) q ∂cellMeasure

theorem LocalRegular.curl_test {C K : Set Space} (h : LocalRegular C K B)
    (closed : IsClosed C) (inc : U ⊆ C) (mu : MeasurableSet U)
    (curl : ∀ x ∈ U ∩ K, fieldCurl B x = 0)
    {A : Space → Space} (c : ContDiff ℝ 2 A) (k : HasCompactSupport A) (sub : tsupport A ⊆ K) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      (∫ x in U, ⟪fieldCurl A x,B x⟫) = (∫ x in U, fieldDiv Y x) ∧
      ∀ i : CurvedFace, range i.toTestFace.map ⊆ C →
        (∫ q, SmoothBoundary.flux i Y q ∂cellMeasure) = faceCurl i B A := by
  obtain ⟨V,cv,_,eq⟩ := (h.mono sub).extend closed k.isCompact
  have a : ContDiff ℝ 1 A := c.of_le (by norm_num)
  have b : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have off (x) (m : x ∉ tsupport A) : cross (A x) (V x) = 0 := by
    change crossBilinear (A x) (V x) = _
    rw [image_eq_zero_of_notMem_tsupport m,map_zero]
    rfl
  refine ⟨fun y => cross (A y) (V y),(crossBilinear.contDiff.comp a).clm_apply b,
    hasCompactSupport_of_vanish k.isCompact off,?_,?_⟩
  · apply setIntegral_congr_fun mu
    intro x hx
    change ⟪fieldCurl A x,B x⟫ = _
    rw [curl_div_pair a b]
    by_cases m : x ∈ tsupport A
    · have e := eq x ⟨inc hx,m⟩
      have z : fieldCurl V x = 0 := by rw [fieldCurl,e.fderiv_eq,← fieldCurl,curl x ⟨hx,sub m⟩]
      rw [e.self_of_nhds,z,
        inner_zero_left,sub_zero]
    have e := notMem_tsupport_iff_eventuallyEq.mp m
    simp [fieldCurl,e.fderiv_eq,image_eq_zero_of_notMem_tsupport m,Pi.zero_def,curlOp,PiLp.inner_apply,Fin.sum_univ_three]
  · intro i ran
    apply integral_congr_ae
    filter_upwards with q
    simp only [SmoothBoundary.flux]
    by_cases m : i.toTestFace.map q ∈ tsupport A
    · rw [(eq _ ⟨ran (mem_range_self q),m⟩).self_of_nhds]
    rw [image_eq_zero_of_notMem_tsupport m]
    simp [cross,crossProduct]

theorem stack_reference_curl (i o : CurvedFace) {K U V : Set Space}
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
    {A : Space → Space} (c : ContDiff ℝ 2 A) (k : HasCompactSupport A)
    (sub : tsupport A ⊆ interior K) :
    (∫ x in core i.R i.z, ⟪fieldCurl A x,F x⟫) = -faceCurl i F A ∧
    (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,G x⟫) =
      faceCurl i G A - faceCurl o G A ∧
    (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,H x⟫) = faceCurl o H A := by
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
  · obtain ⟨Y,d,_,e,tan⟩ := cf.curl_test isClosed_closure subset_closure dom.oi.measurableSet
      (fun x h => (vf x h).1) c k sub
    rw [e,core_gauss i oi axis dom.ci d,tan i ri]
  · obtain ⟨Y,d,_,e,tan⟩ := cg.curl_test (U := core o.R o.z \ core i.R i.z) (isClosed_closure.sdiff dom.oi)
      (fun _ h => ⟨subset_closure h.1,h.2⟩) (dom.oo.measurableSet.diff dom.oi.measurableSet)
      (fun x h => (vg x h).1) c k sub
    rw [e,shell_gauss i o oi oo dom.ci dom.co axis nest d,
      tan i (fun _ m => ⟨subset_closure (nest (ri m)),ei m⟩),
      tan o (fun _ m => ⟨ro m,fun h => eo m (nest (subset_closure h))⟩)]
  · obtain ⟨Y,d,hk,e,tan⟩ := ch.curl_test dom.oo.isClosed_compl Subset.rfl
      dom.oo.measurableSet.compl (fun x h => (vh x h).1) c k sub
    rw [e,exterior_gauss o oo (nest (subset_closure axis)) dom.co d hk,
      tan o eo]

theorem LocalRegular.curl_sum {C K : Set Space} (h : LocalRegular C K B)
    (closed : IsClosed C) (inc : U ⊆ C) (mu : MeasurableSet U)
    {A : Space → Space} (c : ContDiff ℝ 2 A) (k : HasCompactSupport A) (sub : tsupport A ⊆ K)
    (v : ShellL2 U) :
    (∫ x in U, ⟪fieldCurl A x,(B + v) x⟫) =
      (∫ x in U, ⟪fieldCurl A x,B x⟫) + ∫ x in U, ⟪fieldCurl A x,v x⟫ := by
  obtain ⟨V,cv,kv,eq⟩ := (h.mono sub).extend closed k.isCompact
  have m := curl_L2 c k U
  have mv : MemLp V 2 (volume.restrict U) :=
    (cv.continuous.memLp_of_hasCompactSupport kv).restrict U
  have iv (w : ShellL2 U) : IntegrableOn (fun x => ⟪fieldCurl A x,w x⟫) U := by
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp _) w).congr
    filter_upwards [m.coeFn_toLp] with y hy
    rw [hy]
  have ib : IntegrableOn (fun x => ⟪fieldCurl A x,B x⟫) U := by
    apply (iv (mv.toLp _)).congr
    filter_upwards [ae_restrict_mem mu,mv.coeFn_toLp] with x hx he
    rw [he]
    by_cases z : x ∈ tsupport A
    · rw [(eq _ ⟨inc hx,z⟩).self_of_nhds]
    have e := notMem_tsupport_iff_eventuallyEq.mp z
    simp [fieldCurl,e.fderiv_eq,Pi.zero_def,curlOp,PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Pi.add_apply,inner_add_right]
  exact integral_add ib (iv v)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
