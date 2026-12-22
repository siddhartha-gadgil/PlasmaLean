/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpStackAngle

/-! # A periodic scalar criterion for alignment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {K B : Map3} {ω b x r β t : ℝ}

theorem jump_direction (h : MarkedSeed K B ω b) (tr : WindingTrace K B t x r β)
    (pr : 0 < r) {X : Label} (dx : Differentiable ℝ X)
    (xa : ∀ z, X (tr.A z,z.2) = z.1) (ax : ∀ z, tr.A (X z,z.2) = z.1) (z : Plane) :
    fderiv ℝ X z (x,1) = ω ↔ ∃ l : ℝ, tr.X (X z,z.2) = l • B (X z,z.2) := by
  let q : Plane := (X z,z.2)
  obtain ⟨v,w,pw,vel,flow⟩ := tr.flow q
  obtain ⟨a,pa,seed⟩ := h.vel q
  have e : (tr.A q,q.2) = z := Prod.ext (ax z) rfl
  have inv : fderiv ℝ X z (x*w,w) = v := by
    have ha := (tr.aa q (mem_univ _)).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
    have hv := ((dx (tr.A q,q.2)).hasFDerivAt.comp q ha).fderiv
    rw [show X ∘ (fun u : Plane => (tr.A u,u.2)) = Prod.fst from funext xa,
      hasFDerivAt_fst.fderiv] at hv
    have eq : v = fderiv ℝ X (tr.A q,q.2) (fderiv ℝ tr.A q (v,w),w) :=
      DFunLike.congr_fun hv (v,w)
    rw [flow,e] at eq
    exact eq.symm
  have repr : (v,w) = w • ((fderiv ℝ X z (x,1),1) : Plane) := by
    rw [show (x*w,w) = w • ((x,1) : Plane) by ext <;> simp [mul_comm],
      map_smul,smul_eq_mul] at inv
    ext <;> simp [inv]
  constructor
  · intro e'
    rw [e'] at repr
    refine ⟨w*a,?_⟩
    change tr.X q = (w*a) • B q
    rw [← vel,repr,map_smul,seed,mul_smul]
  rintro ⟨l,hl⟩
  have eq : a • ((v,w):Plane) = l • ((ω,1):Plane) := by
    apply h.imm q
    change tr.X q = l • B q at hl
    rw [map_smul,map_smul,vel,hl,seed,smul_comm]
  have aw : a*w = l := by simpa using congrArg Prod.snd eq
  rw [repr,smul_smul,← aw] at eq
  have fst : a*w*fderiv ℝ X z (x,1) = a*w*ω := congrArg Prod.fst eq
  exact mul_left_cancel₀ (mul_pos pa (pr.trans_le pw)).ne' fst

theorem jump_inverse_periods (tr : WindingTrace K B t x r β) {X : Label}
    (xa : ∀ z, X (tr.A z,z.2) = z.1) (ax : ∀ z, tr.A (X z,z.2) = z.1) :
    (∀ a u, X (a+2*π,u) = X (a,u)+2*π) ∧ (∀ a u, X (a,u+2*π) = X (a,u)) := by
  constructor
  · intro a u
    have e := xa (X (a,u)+2*π,u)
    dsimp only at e
    rw [tr.px,ax (a,u)] at e
    exact e
  · intro a u
    have e := xa (X (a,u),u+2*π)
    dsimp only at e
    rw [tr.pu,ax (a,u)] at e
    exact e

theorem jump_direction_periods (tr : WindingTrace K B t x r β) {X : Label}
    (xa : ∀ z, X (tr.A z,z.2) = z.1) (ax : ∀ z, tr.A (X z,z.2) = z.1) :
    (∀ a u, fderiv ℝ X (a+2*π,u) (x,1) = fderiv ℝ X (a,u) (x,1)) ∧
    (∀ a u, fderiv ℝ X (a,u+2*π) (x,1) = fderiv ℝ X (a,u) (x,1)) := by
  obtain ⟨px,pu⟩ := jump_inverse_periods tr xa ax
  have shift (v : Plane) (c : ℝ) (e : ∀ z, X (z+v) = X z+c) (z : Plane) :
      fderiv ℝ X (z+v) (x,1) = fderiv ℝ X z (x,1) := by
    rw [← fderiv_comp_add_right,funext e,fderiv_add_const]
  exact ⟨fun a u => by simpa using shift (2*π,0) (2*π) (fun ⟨i,j⟩ => by simp [px]) (a,u),
    fun a u => by simpa using shift (0,2*π) 0 (fun ⟨i,j⟩ => by simp [pu]) (a,u)⟩

end PlasmaLean.Circular.Construction.Flow.Persist
