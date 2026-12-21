/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAngleEnergy
public import PlasmaLean.Design.CircularTraceLift

/-! # A bounded decomposition of the meridional tangent perpendicular to a seed field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Fields Set Real PlasmaLean.Circular.CoilControl.Newton
open scoped InnerProductSpace

theorem transverse_frame {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω)
    (bx : ∀ a u, B (a+2*π,u) = B (a,u)) (bu : ∀ a u, B (a,u+2*π) = B (a,u)) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ∃ d : ℝ, |d| ≤ M ∧ ∃ Q : Space, ‖Q‖ ≤ M ∧
      ⟪B z,Q⟫_ℝ = 0 ∧ fderiv ℝ K z (1,0) = Q + d • B z := by
  let P := fun z => fderiv ℝ K z (1,0)
  let d := fun z => ⟪B z,P z⟫_ℝ / ⟪B z,B z⟫_ℝ
  let Q := fun z => P z - d z • B z
  have pos (z) : 0 < ⟪B z,B z⟫_ℝ := h.pos z
  have cb : Continuous B := by
    rw [← h.gradient]
    exact (gradient_analytic h.ak h.af h.imm).continuous
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun z =>
    ((h.ak z (mem_univ _)).fderiv.continuousAt.clm_apply continuousAt_const)
  have cd : Continuous d := (cb.inner cp).div (cb.inner cb) (fun z => (pos z).ne')
  have cq : Continuous Q := cp.sub (cd.smul cb)
  have per {v : Plane} (eq : ∀ z, K (z+v) = K z) (z : Plane) : P (z+v) = P z := by
    unfold P
    rw [← fderiv_comp_add_right,funext eq]
  have px (a u) : P (a+2*π,u) = P (a,u) := by
    simpa using per (v := (2*π,0)) (fun ⟨x,y⟩ => by simpa using h.kx x y) (a,u)
  have pu (a u) : P (a,u+2*π) = P (a,u) := by
    simpa using per (v := (0,2*π)) (fun ⟨x,y⟩ => by simpa using h.ku x y) (a,u)
  obtain ⟨M,pm,bd⟩ := periodic_scalar_bound (cd.abs.add cq.norm)
    (fun a u => by simp [Q,d,px,bx]) (fun a u => by simp [Q,d,pu,bu])
  refine ⟨M,pm,fun z => ?_⟩
  have b := (le_abs_self _).trans (bd z)
  refine ⟨d z,(le_add_of_nonneg_right (norm_nonneg _)).trans b,
    Q z,(le_add_of_nonneg_left (abs_nonneg _)).trans b,?_,?_⟩
  · rw [show Q z = P z - d z • B z from rfl,inner_sub_right,real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pos z).ne').symm
  · exact (sub_add_cancel _ _).symm

end PlasmaLean.Circular.Construction.Flow
