/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCostPair

/-! # Contracting the separation of neighbouring descent paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


def secondInc (F : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) := F (q+v)+F (q-v)-2*F q

theorem contract_step {H : ℝ} (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (sec : ∀ q v, ‖(A (q+v)-A q)-(A q-A (q-v))‖ ≤ H*‖v‖^2)
    (q v : ℝ × ℝ) (nv : ‖v‖ ≤ 1) (rp : 0 < r) (small : 2*C*r ≤ c) :
    ∃ z, secondInc F q v ≤ secondInc F z ((1-r) • v) +
      r*((H+2*C+4*C^2/c)*‖v‖^2) + (8*C+2*(C+2*C^2/c))*r^2 := by
  obtain ⟨z,hz,u⟩ := cone_step sol cp Cp lo hi lip rp small
    (show ‖q-q‖ ≤ r by simpa using rp.le)
  let d := r⁻¹ • (q-z)
  have nd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),hz,inv_mul_cancel₀ rp.ne']
  have rd : r • d = q-z := smul_inv_smul₀ rp.ne' _
  have one (w : ℝ × ℝ) (nw : ‖w‖ ≤ 1) :
      F (q+w)-F (z+(1-r) • w) ≤ r*‖A (q+w) (d+w)‖ + 4*C*r^2 := by
    apply (cone_upper dom lip (q+w) (z+(1-r) • w)).trans
    have e : q+w-(z+(1-r) • w) = r • (d+w) := by
      rw [smul_add,rd,sub_smul,one_smul]
      abel
    rw [e,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg rp.le]
    have bd : r*‖d+w‖ ≤ 2*r := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le d w]) rp.le
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bd 2) Cp.le]
  have a := one v nv
  have b := one (-v) (by rwa [norm_neg])
  rw [smul_neg,← sub_eq_add_neg,← sub_eq_add_neg,← sub_eq_add_neg] at b
  rw [← rd,map_smul,norm_smul,Real.norm_of_nonneg rp.le] at u
  have cost := mul_le_mul_of_nonneg_left (cost_pair cp lo hi lip sec q v d nd) rp.le
  refine ⟨z,?_⟩
  unfold secondInc
  linarith

end PlasmaLean.Circular.Construction.Flow
