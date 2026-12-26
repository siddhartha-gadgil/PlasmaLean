/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFaceLongitude
public import PlasmaLean.Design.CircularStackReciprocalGauss
public import PlasmaLean.Design.CircularMovingChartPressure

/-! # Meridional period by the core divergence theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

open CurvedFace Design.RationalStellarator

theorem cross_div_zero {F G : Space → Space} {x : Space}
    (a : DifferentiableAt ℝ F x) (b : DifferentiableAt ℝ G x)
    (hf : fieldCurl F x = 0) (hg : fieldCurl G x = 0) :
    fieldDiv (fun y => crossBilinear (F y) (G y)) x = 0 := by
  have e : fieldDiv (fun y => crossBilinear (F y) (G y)) x =
      ⟪fieldCurl F x,G x⟫ - ⟪fieldCurl G x,F x⟫ := by
    rw [fieldDiv,(crossBilinear.hasFDerivAt_of_bilinear a.hasFDerivAt b.hasFDerivAt).fderiv]
    simp [divOp,fieldCurl,curlOp,PiLp.inner_apply,Fin.sum_univ_three,crossBilinear_apply,
      cross,crossProduct]
    ring
  simp [e,hf,hg]

open Metric
private theorem cut_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : WithTop ℕ∞} (le : n ≤ 2) (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact ((show ContDiff ℝ 2 χ by simpa using smooth).of_le le).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]

theorem longitude_integral (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) (dom : closure (core i.R i.z) ⊆ domain)
    {Ω : Set Space} {B : Space → Space} (vac : VacuumField Ω B)
    (sub : closure (core i.R i.z) ⊆ Ω) :
    (∫ q, flux i (fun x => cross (B x) (longitudeField x)) q ∂cellMeasure) = 0 := by
  obtain ⟨U,op,inc,c,h⟩ := longitude_closed
  let W := fun x => crossBilinear (B x) (longitudeField x)
  have reg : ContDiffOn ℝ 1 W (Ω ∩ U) :=
    (crossBilinear.contDiff.comp_contDiffOn
      ((vac.contDiffOn.of_le (by simp)).mono inter_subset_left)).clm_apply (c.mono inter_subset_right)
  obtain ⟨F,cf,_,eq⟩ := cut_regular cp (vac.isOpen.inter op)
    (subset_inter sub (dom.trans inc)) (by norm_num) reg
  have z : (∫ x in core i.R i.z, fieldDiv F x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have y := subset_closure hx
    rw [fieldDiv,(eq x y).fderiv_eq]
    exact cross_div_zero (vac.analyticOnNhd x (sub y)).differentiableAt
      ((c.contDiffAt (op.mem_nhds (inc (dom y)))).differentiableAt one_ne_zero)
      (vac.curl_eq_zero x (sub y)) (h x (inc (dom y)))
  rw [core_gauss i out axis cp cf,neg_eq_zero] at z
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards with q
  have m : i.toTestFace.map q ∈ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact Or.inr (mem_range_self _)
  rw [flux,flux,(eq _ m).eq_of_nhds]
  rfl

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
