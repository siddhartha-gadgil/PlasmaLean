/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpRigidity

/-! # Strict sign of the period change at equal energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

theorem jump_sign {K B : Map3} {ω b x r β : ℝ}
    (h : MarkedSeed K B ω b) (tr : WindingTrace K B 0 x r β)
    (pr : 0 < r) (ne : x ≠ ω) : 0 < (β-b)*(x-ω) := by
  have sgn (z : Plane) : ⟪tr.X z-B z,B z⟫ < 0 ∧ 0 < ⟪tr.X z-B z,tr.X z⟫ := by
    have pos := real_inner_self_pos.mpr (sub_ne_zero.mpr
      (show tr.X z ≠ B z from fun e => ne (equal_winding h tr e)))
    rw [inner_sub_right] at pos
    rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm (B z) (tr.X z)] at pos
    rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm (B z) (tr.X z)]
    constructor <;> linarith [tr.jump z]
  have cf : ContDiff ℝ 1 (tr.F-h.F) := tr.af.contDiff.sub h.af.contDiff
  have fa (a u : ℝ) : (tr.F-h.F) (a+2*π,u) = (tr.F-h.F) (a,u)+2*π*(β-b) := by
    simp only [Pi.sub_apply,tr.fx,h.fx]
    ring
  have fu (a u : ℝ) : (tr.F-h.F) (a,u+2*π) = (tr.F-h.F) (a,u)+2*π*(tr.c-h.c) := by
    simp only [Pi.sub_apply,tr.fu,h.fu]
    ring
  have dual (z v : Plane) : fderiv ℝ (tr.F-h.F) z v = ⟪tr.X z-B z,fderiv ℝ K z v⟫ := by
    rw [inner_sub_left,tr.dual,h.pot,fderiv_sub (tr.af z (mem_univ _)).differentiableAt
      (h.af z (mem_univ _)).differentiableAt]
    rfl
  obtain ⟨p,e⟩ := CoilControl.tilt_critical cf (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Plane → ℝ))
    fa fu (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨a,pa,vel⟩ := h.vel p
  specialize e (ω,1)
  rw [dual,vel,real_inner_smul_right,(hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv] at e
  change a * _ = (β-b)*ω+(tr.c-h.c)*1 at e
  have lo : (β-b)*ω+(tr.c-h.c) < 0 := by linarith [mul_neg_of_pos_of_neg pa (sgn p).1]
  obtain ⟨q,d⟩ := CoilControl.tilt_critical cf tr.aa.contDiff fa fu tr.px tr.pu
  obtain ⟨v,w,pw,flow,wnd⟩ := tr.flow q
  specialize d (v,w)
  rw [dual,flow,wnd] at d
  have hi : 0 < (β-b)*x+(tr.c-h.c) := by
    apply pos_of_mul_pos_left _ (pr.le.trans pw)
    linarith [(sgn q).2]
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
