/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnglePointwise
public import PlasmaLean.Design.CircularAngleFrame

/-! # Quantitative separation of both pairs of field directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric
open scoped RealInnerProductSpace

theorem line_bound {V B Q : Space} {u c M : ℝ} (pu : 0 < u) (pm : 0 < M)
    (orth : ⟪B,Q⟫ = 0) (cap : ‖Q‖ ≤ M)
    (h : c ≤ |⟪(u^2)⁻¹ • (V-B), Q⟫|) :
    ∀ l : ℝ, c/M*u^2 ≤ ‖V-l • B‖ := by
  intro l
  rw [real_inner_smul_left,inner_sub_left,orth,sub_zero,abs_mul,
    abs_of_pos (by positivity : 0 < (u^2)⁻¹),le_inv_mul_iff₀ (by positivity : 0 < u^2)] at h
  have hi := abs_real_inner_le_norm (V-l • B) Q
  rw [inner_sub_left,real_inner_smul_left,orth,mul_zero,sub_zero] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ pm,mul_comm c]
  exact h.trans (hi.trans (mul_le_mul_of_nonneg_left cap (norm_nonneg _)))

theorem line_perturb {V B W : Space} {g : ℝ}
    (gap : ∀ l : ℝ, g ≤ ‖V-l • B‖) (le : ‖V‖ ≤ ‖W‖) (bd : ‖W-B‖ ≤ g/4) :
    ∀ l : ℝ, g/2 ≤ ‖V-l • W‖ := by
  intro l
  rcases le_total |l| 2 with small | big
  · have tri := norm_add_le (V-l • W) (l • (W-B))
    rw [show V-l • W + l • (W-B) = V-l • B by rw [smul_sub]; abel,
      norm_smul,Real.norm_eq_abs] at tri
    linarith [gap l,mul_le_mul_of_nonneg_right small (norm_nonneg (W-B))]
  · have base := gap 0
    rw [zero_smul,sub_zero] at base
    have tri := norm_sub_norm_le (l • W) V
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev] at tri
    linarith [mul_le_mul_of_nonneg_right big (norm_nonneg W),norm_nonneg V]

theorem transverse_test {V B P Q : Space} {u c b M D d : ℝ}
    (pu : 0 < u) (pm : 0 < M) (bd : |d| ≤ M) (cap : ‖Q‖ ≤ M)
    (orth : ⟪B,Q⟫ = 0) (eq : P = Q + d • B)
    (tiny : M*(u+u^2*D^2/2) < c/4)
    (close : ‖V-B‖ ≤ u^2*D) (jump : ‖V‖^2 = ‖B‖^2 + 2*u^3)
    (large : c*u^2 < |b|)
    (avg : |⟪(u^2)⁻¹ • (V-B),P⟫ - (u^2)⁻¹*b| < c/4) :
    ∀ l : ℝ, (c/2)/M*u^2 ≤ ‖V-l • B‖ := by
  apply line_bound pu pm orth cap
  have hi : c < |(u^2)⁻¹*b| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (u^2)⁻¹),lt_inv_mul_iff₀ (by positivity : 0 < u^2),
      mul_comm]
    exact large
  let Y := (u^2)⁻¹ • (V-B)
  have along : |d*⟪Y,B⟫| < c/4 := by
    rw [abs_mul]
    exact (mul_le_mul bd (angle_energy pu close jump) (abs_nonneg _) pm.le).trans_lt tiny
  rw [eq,inner_add_right,real_inner_smul_right,abs_sub_comm] at avg
  change |(u^2)⁻¹*b - (⟪Y,Q⟫ + d*⟪Y,B⟫)| < c/4 at avg
  change c/2 ≤ |⟪Y,Q⟫|
  linarith [abs_sub_abs_le_abs_sub ((u^2)⁻¹*b) (⟪Y,Q⟫ + d*⟪Y,B⟫),
    abs_add_le ⟪Y,Q⟫ (d*⟪Y,B⟫)]

end PlasmaLean.Circular.Construction.Flow
