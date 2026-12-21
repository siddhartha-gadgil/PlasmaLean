/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarConstruction
public import PlasmaLean.Theory.Fields.QSBallEstimate

/-! # Divergence of a magnetic stress row in a vacuum region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open Fields.QSRank Forms
open scoped InnerProductSpace

def row (μ p : ℝ) (v b : Space) : Space :=
  (p + ‖b‖^2/(2*μ)) • v - (⟪v,b⟫_ℝ/μ) • b

theorem row_smooth (μ p : ℝ) (v : Space) : ContDiff ℝ 1 (row μ p v) := by
  unfold row
  simp only [div_eq_mul_inv,← real_inner_self_eq_norm_sq]
  exact (contDiff_const.add ((contDiff_id.inner ℝ contDiff_id).mul contDiff_const)).smul contDiff_const |>.sub
    (((contDiff_const.inner ℝ contDiff_id).mul contDiff_const).smul contDiff_id)

theorem row_div {Ω : Set Space} {B : Space → Space} (vac : VacuumField Ω B)
    {x : Space} (hx : x ∈ Ω) (μ p : ℝ) (v : Space) : fieldDiv (row μ p v ∘ B) x = 0 := by
  have d := (vac.differentiableAt hx).hasFDerivAt
  have a := (d.norm_sq.const_smul ((2*μ)⁻¹)).const_add p
  have b := ((innerSL ℝ v).hasFDerivAt.comp x d).const_smul μ⁻¹
  have c : DifferentiableAt ℝ (fun _ : Space => v) x := differentiableAt_const _
  have split : row μ p v ∘ B = (fun y => (p + (2*μ)⁻¹ • ‖B y‖^2) • v) -
      (fun y => (μ⁻¹ • ((innerSL ℝ v) ∘ B) y) • B y) := by
    funext y
    simp [row,div_eq_inv_mul]
  erw [split,fieldDiv,fderiv_sub (a.differentiableAt.smul c) (b.differentiableAt.smul d.differentiableAt),
    divOp_sub,← fieldDiv,← fieldDiv,fieldDiv_smul a.differentiableAt c,
    fieldDiv_smul b.differentiableAt d.differentiableAt,vac.div_eq_zero x hx,along,along,
    a.fderiv,b.fderiv]
  have sym := inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero x hx) v (B x)
  simp [fieldDiv,divOp]
  rw [real_inner_comm _ (B x),sym,real_inner_comm v]
  ring

end PlasmaLean.Circular.Construction.Flow.Stress
