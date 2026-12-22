/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpDirection

/-! # Uniform separation from the line spanned by the seed field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

theorem jump_gap {K B : Map3} {ω b x r β t : ℝ} (h : MarkedSeed K B ω b)
    (tr : WindingTrace K B t x r β) (ne : ∀ z, ¬ ∃ l : ℝ, tr.X z = l • B z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖tr.X z - l • B z‖ := by
  let P := fun z => fderiv ℝ K z (ω,1)
  have pp (z) : 0 < ⟪P z,P z⟫ := by
    apply real_inner_self_pos.mpr
    intro e
    have eq : (ω,1) = (0 : Plane) := h.imm z (e.trans (map_zero _).symm)
    simpa using congrArg Prod.snd eq
  let d := fun z => ⟪tr.X z,P z⟫ / ⟪P z,P z⟫
  let D := fun z => ‖tr.X z - d z • P z‖
  have pos (z) : 0 < D z := by
    apply norm_sub_pos_iff.mpr
    intro e
    obtain ⟨a,_,ha⟩ := h.vel z
    apply ne z
    exact ⟨d z*a,by rw [e,mul_smul]; unfold P; rw [ha]⟩
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun z =>
    (h.ak z (mem_univ _)).fderiv.continuousAt.clm_apply continuousAt_const
  have cx : Continuous tr.X := tr.ax.continuous
  have cd : Continuous d := (cx.inner cp).div (cp.inner cp) (fun z => (pp z).ne')
  have cD : Continuous D := (cx.sub (cd.smul cp)).norm
  have per {v : Plane} (eq : ∀ z, K (z+v) = K z) (z : Plane) : P (z+v) = P z := by
    unfold P
    rw [← fderiv_comp_add_right,funext eq]
  have px (a u) : P (a+2*π,u) = P (a,u) := by
    simpa using per (v := (2*π,0)) (fun ⟨x,y⟩ => by simpa using h.kx x y) (a,u)
  have pu (a u) : P (a,u+2*π) = P (a,u) := by
    simpa using per (v := (0,2*π)) (fun ⟨x,y⟩ => by simpa using h.ku x y) (a,u)
  obtain ⟨M,pm,bd⟩ := periodic_scalar_bound (cD.inv₀ (fun z => (pos z).ne'))
    (fun a u => by simp [D,d,px,tr.xa]) (fun a u => by simp [D,d,pu,tr.xu])
  refine ⟨M⁻¹,inv_pos.mpr pm,?_⟩
  intro z l
  have low : M⁻¹ ≤ D z := by
    have k : (D z)⁻¹ ≤ M := (le_abs_self _).trans (bd z)
    exact (inv_le_comm₀ pm (pos z)).mpr k
  obtain ⟨a,pa,vel⟩ := h.vel z
  have e : l • B z = (l/a) • P z := by
    unfold P
    rw [vel,← mul_smul,div_mul_cancel₀ _ pa.ne']
  have orth : ⟪tr.X z-d z • P z,P z⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pp z).ne').symm
  have sq : ‖tr.X z - l • B z‖^2 =
      D z^2 + ‖(d z-l/a) • P z‖^2 := by
    rw [e,show tr.X z - (l/a) • P z =
      (tr.X z-d z • P z) + (d z-l/a) • P z by rw [sub_smul]; abel,
      norm_add_sq_real,real_inner_smul_right,orth]
    unfold D
    ring
  exact low.trans (by nlinarith [sq_nonneg ‖(d z-l/a) • P z‖,norm_nonneg (tr.X z - l • B z)])

end PlasmaLean.Circular.Construction.Flow.Persist
