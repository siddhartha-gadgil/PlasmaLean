/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIncomingDirection

/-! # Symmetric differences at a viscosity solution -/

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

private theorem symmetric_norm (u v : Space) :
    (‖u+v‖ + ‖u-v‖ - 2*‖u‖)*‖u‖ ≤ ‖v‖^2 := by
  nlinarith [norm_add_sq_real u v,norm_sub_sq_real u v,
    sq_nonneg (‖u+v‖ - ‖u‖),sq_nonneg (‖u-v‖ - ‖u‖)]

private theorem frozen_upper (dom : Dominated A F) (Cp : 0 < C)
    (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖) {z v : ℝ × ℝ}
    (hz : ‖q-z‖ = r) (hv : ‖v‖ ≤ r) :
    F (q+v) - F z ≤ ‖A q (q-z) + A q v‖ + 6*C*r^2 := by
  have e : q+v-z = q-z+v := by abel
  have b : ‖q+v-z‖ ≤ 2*r := by rw [e]; linarith [norm_add_le (q-z) v]
  have rp := (norm_nonneg v).trans hv
  have a := ((A (q+v)-A q).le_opNorm (q+v-z)).trans
    (mul_le_mul_of_nonneg_right (lip (q+v) q) (norm_nonneg _))
  rw [sub_apply,add_sub_cancel_left] at a
  have l := (norm_sub_norm_le _ _).trans (a.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hv Cp.le) b (norm_nonneg _) (by positivity)))
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) Cp.le
  rw [← map_add,← e]
  linarith [cone_upper dom lip (q+v) z]

theorem symmetric_step (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (rp : 0 < r) (small : 2*C*r ≤ c) {v : ℝ × ℝ} (hv : ‖v‖ ≤ r) (q : ℝ × ℝ) :
    F (q+v) + F (q-v) - 2*F q ≤ (14*C+2*(2*C^2/c))*r^2 + (C*‖v‖)^2/(c*r) := by
  obtain ⟨z,hz,u⟩ := cone_step sol cp Cp lo hi lip rp small
    (show ‖q-q‖ ≤ r by simpa using rp.le)
  have a := frozen_upper dom Cp lip hz hv
  have b := frozen_upper dom Cp lip hz (show ‖-v‖ ≤ r by rwa [norm_neg])
  rw [map_neg,← sub_eq_add_neg,← sub_eq_add_neg] at b
  have low := lo q (q-z)
  rw [hz] at low
  have ns := symmetric_norm (A q (q-z)) (A q v)
  have bound : ‖A q (q-z) + A q v‖ + ‖A q (q-z) - A q v‖ - 2*‖A q (q-z)‖ ≤
      (C*‖v‖)^2/(c*r) := by
    refine le_trans ((le_div_iff₀ ((mul_pos cp rp).trans_le low)).mpr ns) ?_
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hi q v) 2) (by positivity) low
  linarith

end PlasmaLean.Circular.Construction.Flow
