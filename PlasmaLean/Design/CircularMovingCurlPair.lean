/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStackIncident

/-! # Boundary transport by a compactly supported curl -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace


theorem curl_div_pair {A B : Space → Space} (ca : ContDiff ℝ 1 A) (cb : ContDiff ℝ 1 B)
    (x : Space) :
    fieldDiv (fun y => cross (A y) (B y)) x =
      ⟪fieldCurl A x,B x⟫ - ⟪fieldCurl B x,A x⟫ := by
  have h := crossBilinear.hasFDerivAt_of_bilinear
    (ca.differentiable one_ne_zero x).hasFDerivAt
    (cb.differentiable one_ne_zero x).hasFDerivAt
  change fieldDiv (fun y => crossBilinear (A y) (B y)) x = _
  rw [fieldDiv,h.fderiv]
  simp only [divOp, Fin.sum_univ_three,add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, crossBilinear_apply, PiLp.add_apply]
  simp [fieldCurl,curlOp,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem curl_L2 {A : Space → Space} (ca : ContDiff ℝ 2 A) (k : HasCompactSupport A)
    (D : Set Space) : MemLp (fieldCurl A) 2 (volume.restrict D) := by
  have c : Continuous (fieldCurl A) := by
    have da := ca.continuous_fderiv (by norm_num)
    unfold fieldCurl curlOp
    fun_prop
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  exact (c.memLp_of_hasCompactSupport kc).restrict D

theorem curl_pair (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {A : Space → Space} (ca : ContDiff ℝ 2 A) (k : HasCompactSupport A)
    {φ : Space → ℝ} (cφ : ContDiff ℝ 2 φ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,gradient φ x⟫) =
      ∫ q, flux i (fun y => cross (A y) (gradient φ y)) q ∂cellMeasure := by
  obtain ⟨cg,z⟩ := gradient_test cφ
  have a : ContDiff ℝ 1 A := ca.of_le (by norm_num)
  have c : ContDiff ℝ 1 (fun y => cross (A y) (gradient φ y)) :=
    (crossBilinear.contDiff.comp a).clm_apply cg
  have kc : HasCompactSupport (fun y => cross (A y) (gradient φ y)) := by
    refine k.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear (A x) _ = _
    rw [hx,map_zero]
    rfl
  rw [← exterior_gauss i out axis cp c kc]
  apply integral_congr_ae
  filter_upwards with x
  rw [curl_div_pair a cg,show fieldCurl (gradient φ) x = 0 from z x,inner_zero_left,sub_zero]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
