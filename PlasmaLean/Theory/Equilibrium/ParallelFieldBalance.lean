/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.VacuumPressure
public import PlasmaLean.Theory.Fields.CurlProduct
public import PlasmaLean.Theory.Fields.FluxSurfaceTwoForm
public import PlasmaLean.Theory.Kinetic.GuidingCentre

/-!
# Static scalar pressure for a field parallel to a vacuum guide

A scalar multiple of a prescribed guide retains its field-line geometry wherever
the multiplier is positive. Its actual Maxwell divergence and current determine
the differential of the multiplier along the guide and that of scalar pressure.
These identities are the physical input to the analytic rigidity argument.
-/

public section
noncomputable section
namespace PlasmaLean.VacuumPressure

open Fields Vacuum Contract Kinetic.GuidingCentre
open scoped RealInnerProductSpace

/-- The divergence product rule for a scalar multiplier of an actual spatial
magnetic field, using the kernel derivative in Cartesian space. -/
theorem fieldDiv_mul_field {f : Space → ℝ} {H : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hH : DifferentiableAt ℝ H x) :
    fieldDiv (fun y => f y • H y) x = f x * fieldDiv H x + fderiv ℝ f x (H x) := by
  have hd : HasFDerivAt (fun y => f y • H y)
      (f x • fderiv ℝ H x + (fderiv ℝ f x).smulRight (H x)) x :=
    hf.hasFDerivAt.smul hH.hasFDerivAt
  rw [fieldDiv, hd.fderiv, divOp_apply, fieldDiv, divOp_apply, ← inner_gradient_left,
    inner_coords3]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [show ∀ i, coordVec i = basis i from fun _ => rfl, fderiv_apply_basis]
  ring

/-- Force balance for the rescaled field implies two exact differential identities.
The normal pressure force is computed from the curl of the rescaled field itself. -/
theorem BalanceOn.rescaled_differentials {Ω : Set Space} {f p : Space → ℝ}
    {H : Space → Space} {x : Space} {μ : ℝ} (vac : VacuumField Ω H) (hx : x ∈ Ω)
    (hf : DifferentiableAt ℝ f x) (div : fieldDiv (fun y => f y • H y) x = 0)
    (bal : BalanceOn μ (fun y => f y • H y) p Ω) :
    fderiv ℝ f x (H x) = 0 ∧
    fderiv ℝ p x = (-(f x * ‖H x‖ ^ 2) / μ) • fderiv ℝ f x := by
  have hH := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  rw [fieldDiv_mul_field hf hH, vac.div_eq_zero x hx, mul_zero, zero_add] at div
  refine ⟨div, ?_⟩
  have hc := vac.curl_eq_zero x hx
  rw [fieldCurl, curlOp_eq_fieldsCurl] at hc
  have hgrad := (bal.hasGradientAt x hx).gradient
  rw [ampereCurrent, curl_fderiv_smul hf hH, hc, smul_zero, zero_add, cross_smul_left',
    cross_smul_right', cross_cross_eq, inner_gradient_left, div, zero_smul,
    zero_sub, real_inner_self_eq_norm_sq] at hgrad
  ext w
  rw [← inner_gradient_left, hgrad]
  simp only [real_inner_smul_left, inner_neg_left, inner_gradient_left,
    smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end PlasmaLean.VacuumPressure
