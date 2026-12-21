/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareDirection
public import PlasmaLean.Design.CircularPrepareMixed



/-! # Angular derivatives of the energy and winding errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

namespace Labels
open JetData

private theorem du {f : Angular} {z : Angles} (h : ContDiffAt ℂ 2 f z) :
    DifferentiableAt ℂ (fun w => fderiv ℂ f w (0,1)) z := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℂ ℂ ((0,1):Angles)).differentiableAt.comp z d

theorem Smooth.errors {g : Labels} {s : ℝ} (sm : g.Smooth s) {z : Angles} (hz : z ∈ strip s)
    (dj : DifferentiableAt ℂ g.jac z) (dp : DifferentiableAt ℂ g.mom z) (ω : ℝ)
    {H V : Angles → Angles → ℂ} (ind : ∀ a, H (a,z.2) = H z ∧ V (a,z.2) = V z)
    (dh : DifferentiableAt ℂ (H z) (g.phase z)) (dv : DifferentiableAt ℂ (V z) (g.phase z))
    (eq : fderiv ℂ (H z) (g.phase z) (0,1) = V z (g.phase z))
    (ch : DifferentiableAt ℂ (fun w => H w (g.phase w)) z)
    (cv : DifferentiableAt ℂ (fun w => V w (g.phase w)) z) :
    let j := g.jet ω H V
    (j z).Ea = fderiv ℂ (fun w => (j w).E) z (1,0) ∧
    (j z).Ra = fderiv ℂ (fun w => (j w).R) z (1,0) := by
  have dx := (sm.x z hz).differentiableAt (by norm_num)
  have dg : DifferentiableAt ℂ g.phase z := dx.prodMk dp
  have e (L : Angles →L[ℂ] ℂ) :
      L (fderiv ℂ g.phase z (1,0)) = L (1,0)*g.jac z + L (0,1)*fderiv ℂ g.mom z (1,0) := by
    unfold phase
    rw [(dx.hasFDerivAt.prodMk dp.hasFDerivAt).fderiv]
    nth_rw 1 [gradient_eq L]
    rfl
  have a := angular_chain (fun a => (ind a).1) dg dh ch
  have b := angular_chain (fun a => (ind a).2) dg dv cv
  rw [e,eq] at a
  rw [e] at b
  have xu := (du (sm.x z hz)).hasFDerivAt
  have wu := (du (sm.w z hz)).hasFDerivAt
  have de := (wu.fun_sub (dp.hasFDerivAt.fun_mul xu)).fun_add ch.hasFDerivAt
  have dr := cv.hasFDerivAt.fun_sub (xu.fun_add (dj.hasFDerivAt.const_mul (ω:ℂ)))
  simp only [Ea,Ra,E,R,jet]
  rw [de.fderiv,dr.fderiv]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,a,b,sm.jac_u hz dj]
  constructor
  · ring
  · trivial

end Labels

end PlasmaLean.Circular.CoilControl.Newton
