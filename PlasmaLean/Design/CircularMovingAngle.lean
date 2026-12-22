/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpGap

/-! # Field separation detected by the derivative of the straightening label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {K B : Map3} {x β t y r b : ℝ}

theorem moving_angle (h : MarkedSeed K B x β) (tr : WindingTrace K B t y r b)
    (pr : 0 < r) (ne : ∀ z, fderiv ℝ tr.A z (x,1) ≠ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • B z‖ := by
  apply jump_gap h tr
  rintro z ⟨l,hl⟩
  obtain ⟨a,pa,seed⟩ := h.vel z
  obtain ⟨v,w,pw,vel,flow⟩ := tr.flow z
  have eq : a • ((v,w) : Plane) = l • ((x,1) : Plane) := by
    apply h.imm z
    rw [map_smul,map_smul,vel,hl,seed,smul_comm]
  have aw : a*w = l := by simpa using congrArg Prod.snd eq
  have e := congrArg (fderiv ℝ tr.A z) eq
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,flow,← aw] at e
  apply ne z
  apply mul_left_cancel₀ (mul_pos pa (pr.trans_le pw)).ne'
  rw [← e]
  ring

theorem moving_angle_close (h : MarkedSeed K B x β) (tr : WindingTrace K B t y r b)
    (pr : 0 < r) (close : ∀ z, |fderiv ℝ tr.A z (x,1)-x| < |x-y|) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • B z‖ := by
  apply moving_angle h tr pr
  intro z eq
  have lt := close z
  rw [eq,abs_sub_comm] at lt
  exact lt_irrefl _ lt

end PlasmaLean.Circular.Construction.Flow.Persist
