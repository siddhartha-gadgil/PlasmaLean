/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet
public import PlasmaLean.Design.CircularPreparePeriods

/-! # Jacobian and momentum from smooth angular labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace Labels.Smooth

variable {s L : ℝ} {g : Labels} (sm : g.Smooth s)
include sm

theorem jac_strip (bd : ∀ z ∈ strip s, ‖g.jac z‖ ≤ L) : StripFunction s L g.jac := by
  refine ⟨?_,bd,?_,?_⟩
  · intro z hz
    exact ((sm.x z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.clm_apply (differentiableAt_const ((1,0) : Angles))
  · intro a u
    simpa [state, readState, jac] using
      congrArg (fun v : State5 => v.2.2.1) (sm.periods a u).1
  · intro a u
    exact congrArg (fun v : State5 => v.2.2.1) (sm.periods a u).2

theorem mom_strip (nz : ∀ z ∈ strip s, g.jac z ≠ 0)
    (bd : ∀ z ∈ strip s, ‖g.mom z‖ ≤ L) : StripFunction s L g.mom := by
  refine ⟨?_,bd,?_,?_⟩
  · intro z hz
    have dx := ((sm.x z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have dw := ((sm.w z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    unfold mom
    simp only [div_eq_mul_inv]
    exact (dw.clm_apply (differentiableAt_const ((1,0) : Angles))).mul
      ((dx.clm_apply (differentiableAt_const ((1,0) : Angles))).inv (nz z hz))
  · intro a u
    simpa [state, readState, mom, jac] using
      congrArg (fun v : State5 => v.2.2.2.2 / v.2.2.1) (sm.periods a u).1
  · intro a u
    exact congrArg (fun v : State5 => v.2.2.2.2 / v.2.2.1) (sm.periods a u).2

theorem jac_real (hs : 0 < s) (re : g.real) : RealTrace g.jac :=
  fun a u => (Labels.derivatives_real hs sm re (a,u)).2.2.1

theorem mom_real (hs : 0 < s) (re : g.real) : RealTrace g.mom := by
  intro a u
  have x := sm.jac_real hs re a u
  have w : (fderiv ℂ g.W (a,u) (1,0)).im = 0 :=
    (Labels.derivatives_real hs sm re (a,u)).2.2.2.2
  simp [mom, Complex.div_im, x, w]

end Labels.Smooth
end PlasmaLean.Circular.CoilControl.Newton
