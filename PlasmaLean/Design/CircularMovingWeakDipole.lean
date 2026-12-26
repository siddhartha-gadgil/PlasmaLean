/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCurlPair
public import PlasmaLean.Design.CircularMovingWeakNeumann

/-! # A weak exterior Neumann correction for a dipole outside the closed plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

theorem curl_solenoidal {A : Space → Space} (c : ContDiff ℝ 2 A) (x : Space) :
    fieldDiv (fieldCurl A) x = 0 := by
  have hβ : ContDiff ℝ 2 (fun y => Forms.flat (A y)) :=
    Forms.flat.toContinuousLinearEquiv.contDiff.comp c
  have h := congrFun (extDeriv_extDeriv hβ (by simp)) x
  have e : extDeriv (fun y => Forms.flat (A y)) = fun y => Forms.flux (fieldCurl A y) :=
    funext fun y => Forms.extDeriv_flat A y
  rw [e, Forms.extDeriv_flux] at h
  simpa using h

theorem dipole_curl_lift {K : Set Space} (cp : IsCompact K)
    (μ : ℝ) {y : Space} (hy : y ∉ K) (u v : Space) :
    ∃ A : Space → Space, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧
      EqOn (fieldCurl A) (dipole μ y u v) K := by
  let a := cross u v
  let F := fun x => (μ/4) • crossBilinear a (inverseCube (x-y))
  have sm : ContDiffOn ℝ 2 F {y}ᶜ := by
    intro x hx
    have d : ContDiffAt ℝ 2 inverseCube (x-y) := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (show x ≠ y from hx)))).of_le
        (by simp)
    exact ((contDiffAt_const (c := μ/4)).smul ((crossBilinear a).contDiff.contDiffAt.comp x
      (d.comp x (contDiffAt_id.sub contDiffAt_const)))).contDiffWithinAt
  have sub : K ⊆ {y}ᶜ := fun x hx (e : x = y) => hy (e ▸ hx)
  obtain ⟨A,ca,k,h⟩ := cut_regular cp isOpen_compl_singleton sub le_rfl sm
  refine ⟨A,ca,k,fun x hx => ?_⟩
  have ne : x ≠ y := sub hx
  have d := (inverseCube_contDiffOn.contDiffAt
    (isOpen_ne.mem_nhds (sub_ne_zero.mpr ne))).differentiableAt (by simp)
  have der := ((crossBilinear a).hasFDerivAt.comp x
    (d.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y))).const_smul (μ/4)
  rw [fieldCurl,Forms.curlOp_eq_curl,(h x hx).fderiv_eq]
  have df : fderiv ℝ F x = (μ/4) •
      (crossBilinear a).comp (fderiv ℝ inverseCube (x-y)) := der.fderiv
  rw [df,curl,map_smul,← curl,curl_cross_inverseCube a (sub_ne_zero.mpr ne),
    dipole_value μ y u v ne,smul_neg,neg_div,neg_smul]

theorem curl_flux_pair (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {A : Space → Space} (ca : ContDiff ℝ 2 A)
    {φ : Space → ℝ} (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,gradient φ x⟫) =
      SmoothBoundary.cell (flux i (fieldCurl A) * (φ ∘ i.toTestFace.map)) := by
  have dc : ContDiff ℝ 1 (fieldCurl A) := by
    have eq : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (ca.fderiv_right (by norm_num))
  have c1 : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  let H := fun x => φ x • fieldCurl A x
  have dg (x) : fieldDiv H x = ⟪fieldCurl A x,gradient φ x⟫ := by
    unfold H
    rw [fieldDiv_smul (c1.differentiable one_ne_zero x) (dc.differentiable one_ne_zero x),
      curl_solenoidal ca,mul_zero,add_zero,real_inner_comm,inner_gradient_left]
    rfl
  rw [← funext dg,exterior_gauss i out axis cp (show ContDiff ℝ 1 H from c1.smul dc)
    (show HasCompactSupport H from k.smul_right),
    cell_eq ((flux_cont i dc.continuous).mul (show Continuous (φ ∘ i.toTestFace.map) from c.continuous.comp i.ak.continuous))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,H,Pi.mul_apply,Function.comp_apply,real_inner_smul_left]
  ring

theorem dipole_neumann (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    (μ : ℝ) {y : Space} (hy : y ∉ closure (core i.R i.z)) (u v : Space) :
    let D := (core i.R i.z)ᶜ
    ∃! b : ShellL2 D, b ∈ gradientSpace D ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, ⟪b x,gradient φ x⟫) =
        -SmoothBoundary.cell (flux i (dipole μ y u v) * (φ ∘ i.toTestFace.map)) := by
  intro D
  obtain ⟨A,ca,k,eq⟩ := dipole_curl_lift cp μ hy u v
  have cover : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact subset_union_right
  have matchF : flux i (fieldCurl A) = flux i (dipole μ y u v) := by
    funext q
    unfold flux
    rw [eq (cover (mem_range_self q))]
  have lift (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (h : HasCompactSupport φ) :
      (∫ x in D, ⟪(-fieldCurl A) x,gradient φ x⟫) =
        -SmoothBoundary.cell (flux i (dipole μ y u v) * (φ ∘ i.toTestFace.map)) := by
    simp only [Pi.neg_apply,inner_neg_left,integral_neg,D,i.curl_flux_pair out axis cp ca c h,matchF]
  obtain ⟨b,mb,_,eb,uniq⟩ := weak_neumann (curl_L2 ca k D).neg
  exact ⟨b,⟨mb,fun φ c h => (eb φ c h).trans (lift φ c h)⟩,
    fun w hw => uniq w hw.1 fun φ c h => (hw.2 φ c h).trans (lift φ c h).symm⟩

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
