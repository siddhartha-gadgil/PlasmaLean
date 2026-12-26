/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphResponseLoad

/-! # Weak shape fields and their scalar boundary loads -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth


variable {U : Set Space} {work : (Space → Space) → ℝ} {φ : Space → ℝ}

private theorem along_test (e : Space) (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    ContDiff ℝ 2 (derivAlong e φ) ∧ HasCompactSupport (derivAlong e φ) ∧
    ContDiff ℝ 2 (rotAlong e φ) ∧ HasCompactSupport (rotAlong e φ) := by
  have dg : ContDiff ℝ 2 (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  refine ⟨dg.inner ℝ contDiff_const,k.of_isClosed_subset (isClosed_tsupport _) ?_,
    (crossBilinear e).contDiff.comp dg,k.of_isClosed_subset (isClosed_tsupport _) ?_⟩
  · exact grad_test_support fun _ h => by simp [derivAlong,h]
  · exact grad_test_support fun x h => by
      change crossBilinear e (gradient φ x) = _
      rw [h,map_zero]

private theorem split_response (data : CurlDatum 10 U work) {v : gradientSpace U}
    (weak : WeakDatum U work v) :
    ∃ A : Space → Space, ContDiff ℝ 9 A ∧
      ∀ (e : Space) (φ : Space → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ x in U, ⟪e,v.val x⟫ * fieldDiv (gradient φ) x) =
        (∫ x in U, fieldDiv (derivAlong e φ • A) x) +
        ∫ x in U, ⟪fieldCurl (rotAlong e φ) x,v.val x⟫ := by
  obtain ⟨F,dF,_,eq⟩ := data
  have d : ContDiff ℝ 9 (fieldCurl F) := by
    have a : fieldCurl F = curlCLM ∘ fderiv ℝ F := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [a]
    exact curlCLM.contDiff.comp (dF.fderiv_right (by norm_num))
  refine ⟨_,d,?_⟩
  intro e φ c k
  obtain ⟨cp,kp,cz,kz⟩ := along_test e c k
  let ψ := derivAlong e φ
  let Z := rotAlong e φ
  have gi : IntegrableOn (fun x => ⟪gradient ψ x,v.val x⟫) U := by
    have m := test_gradient_mem U cp kp
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp _) v.val).congr
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  have cc : Continuous (fieldCurl Z) := by
    have da := cz.continuous_fderiv (by norm_num)
    unfold fieldCurl curlOp Z
    fun_prop
  have kc : HasCompactSupport (fieldCurl Z) := by
    refine (kz.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,Z,hx,curlOp]
  have a : (fun x => ⟪e,v.val x⟫ * fieldDiv (gradient φ) x) =
      fun x => ⟪gradient ψ x,v.val x⟫ + ⟪fieldCurl Z x,v.val x⟫ := by
    funext x
    rw [mul_comm,← real_inner_smul_left,laplace_split c,inner_add_left]
    rfl
  have b : (fun x => ⟪gradient ψ x,v.val x⟫) = fun x => ⟪v.val x,gradient ψ x⟫ :=
    funext fun x => real_inner_comm _ _
  rw [a,integral_add gi (integrable_pair cc kc v),b,weak ψ cp kp,← eq ψ cp]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change _ = fieldDiv (fun y => ψ y • fieldCurl F y) x
  rw [fieldDiv_smul (cp.differentiable (by norm_num) x) (d.differentiable (by norm_num) x),
    curl_solenoidal (dF.of_le (by norm_num)),mul_zero,add_zero,QSRank.along,
    real_inner_comm,inner_gradient_left]


/-- The distributional Laplacian of each zero-extended scalar component
is represented by the oriented loads at the faces of its own region. -/
theorem WeakShape.response_loads {n : ℕ} {i o : CurvedFace} {h k : Plane → ℝ}
    (w : WeakShape n i o h k) (hn : 14 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 11 h) (ph : Periodic h) (ck : ContDiff ℝ 11 k) (pk : Periodic k) :
    ∃ (A B C : Space → Space) (J₁ J₂ : BoundaryCurrent 9 i) (J₃ J₄ : BoundaryCurrent 9 o),
      ContDiff ℝ 9 A ∧ ContDiff ℝ 9 B ∧ ContDiff ℝ 9 C ∧
      ∀ (e : Space) (φ : Space → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
        (∫ x in core i.R i.z, ⟪e,w.innerSide.val x⟫ * fieldDiv (gradient φ) x) =
          -responseLoad i A J₁ e φ ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪e,w.shell.val x⟫ * fieldDiv (gradient φ) x) =
          responseLoad i B J₂ e φ - responseLoad o B J₃ e φ ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪e,w.outside.val x⟫ * fieldDiv (gradient φ) x) =
          responseLoad o C J₄ e φ := by
  obtain ⟨a,b,c⟩ := curl_data i o (n := 10) (by norm_num) oi oo axis ci co nest
    (by norm_num; exact ch) ph (by norm_num; exact ck) pk
  obtain ⟨A,ca,ea⟩ := split_response a w.innerData.datum
  obtain ⟨B,cb,eb⟩ := split_response b w.shellData.datum
  obtain ⟨C,cc,ec⟩ := split_response c w.outerData.datum
  obtain ⟨J₁,J₂,J₃,J₄,fluxes⟩ := w.boundary_currents_two (m := 9) (s := 13)
    (by norm_num) hn oi oo axis ci co nest
  refine ⟨A,B,C,J₁,J₂,J₃,J₄,ca,cb,cc,?_⟩
  intro e φ d l
  obtain ⟨cp,kp,cz,kz⟩ := along_test e d l
  obtain ⟨x,y,z⟩ := fluxes _ cz kz
  have reg {F : Space → Space} (cf : ContDiff ℝ 9 F) :
      ContDiff ℝ 1 (derivAlong e φ • F) :=
    (cp.of_le (by norm_num)).smul (cf.of_le (by norm_num))
  refine ⟨?_,?_,?_⟩
  · rw [ea e φ d l,core_gauss i oi axis ci (reg ca),x,responseLoad,neg_add]
  · rw [eb e φ d l,shell_gauss i o oi oo ci co axis nest (reg cb),y,responseLoad,responseLoad]
    ring
  · rw [ec e φ d l,exterior_gauss o oo (nest (subset_closure axis)) co (reg cc)
      kp.smul_right,z,responseLoad]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
