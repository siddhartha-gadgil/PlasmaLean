/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConeDescent

/-! # Quadratic errors in frozen-metric descent and domination -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F : ℝ × ℝ → ℝ} {C : ℝ}

private theorem norm_change (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (x z v : ℝ × ℝ) : ‖A x v‖ ≤ ‖A z v‖ + C*‖x-z‖*‖v‖ := by
  have b := ((A x - A z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (lip x z) (norm_nonneg _))
  change ‖A x v - A z v‖ ≤ _ at b
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans b)

theorem cone_step {c r : ℝ} {q y : ℝ × ℝ} (sol : ViscosityEikonal A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (rp : 0 < r) (small : 2*C*r ≤ c) (near : ‖q-y‖ ≤ r) :
    ∃ z, ‖y-z‖ = r ∧ ‖A q (y-z)‖ - (C + 2*C^2/c)*r^2 ≤ F y - F z := by
  let a := 2*C*r/c
  have ap : 0 ≤ a := by unfold a; positivity
  have dp : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one cp).mpr small)
  have strict (z) (hz : z ∈ Metric.closedBall y r) (v : ℝ × ℝ) (nv : v ≠ 0) :
      (1-a)*‖A y v‖ < ‖A z v‖ := by
    have dist : ‖y-z‖ ≤ r := by rw [← dist_eq_norm,dist_comm]; exact hz
    have b := (norm_change lip y z v).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dist Cp.le)
        (norm_nonneg _)) _)
    have d : 2*C*r*‖v‖ ≤ a*‖A y v‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (lo y v) ap)
      unfold a
      field_simp
      exact le_rfl
    have p : 0 < C*r*‖v‖ := mul_pos (mul_pos Cp rp) (norm_pos_iff.mpr nv)
    linarith
  obtain ⟨z,hz,b⟩ := cone_descent (q := y) sol rp dp strict
  have e : ‖y-z‖ = r := by rw [← dist_eq_norm,dist_comm]; exact hz
  refine ⟨z,e,le_trans ?_ b⟩
  have d := (norm_change lip q y (y-z)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left near Cp.le)
      (norm_nonneg _)) _)
  have u := mul_le_mul_of_nonneg_left (hi y (y-z)) ap
  rw [e] at d u
  have aeq : a*(C*r) = 2*C^2/c*r^2 := by unfold a; ring
  linarith

theorem cone_upper (dom : Dominated A F) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (q z : ℝ × ℝ) : F q - F z ≤ ‖A q (q-z)‖ + C*‖q-z‖^2 := by
  have cp : 0 ≤ C := by
    have b := (norm_nonneg _).trans (lip (1,0) 0)
    simpa [Prod.norm_def] using b
  apply dom
  intro x hx
  have mem : x ∈ Metric.closedBall q ‖q-z‖ :=
    (convex_closedBall q _).segment_subset
      (by rw [Metric.mem_closedBall,dist_comm,dist_eq_norm])
      (Metric.mem_closedBall_self (norm_nonneg _)) hx
  have d : ‖x-q‖ ≤ ‖q-z‖ := by rw [← dist_eq_norm]; exact mem
  refine (norm_change lip x q (q-z)).trans (add_le_add_right ?_ _)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d cp) (norm_nonneg _)

end PlasmaLean.Circular.Construction.Flow
