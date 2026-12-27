/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces

/-! # Scalar entropy for the two-point variation estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Set Real
open scoped ContDiff
namespace Column.Change

/-- Regularized absolute difference with inverse momentum radius as scale. -/
def phi (r d : ℝ) := √(d^2 + (r⁻¹)^2)
def n (r d : ℝ) := d / phi r d
def m (r d : ℝ) := r⁻¹ / phi r d
def curvature (r d : ℝ) := m r d ^ 2 / phi r d
def dm (r d : ℝ) := -(m r d * n r d) / phi r d

variable {r : ℝ} (hr : 0 < r) (d : ℝ)

theorem phi_sq (r d : ℝ) : phi r d ^ 2 = d^2 + (r⁻¹)^2 :=
  sq_sqrt (by positivity)

theorem abs_le_phi (r d : ℝ) : |d| ≤ phi r d := by
  rw [phi,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem phi_le (r d : ℝ) : phi r d ≤ |d| + |r⁻¹| := by
  nlinarith [phi_sq r d,sq_abs d,sq_abs r⁻¹,mul_nonneg (abs_nonneg d) (abs_nonneg r⁻¹),
    abs_nonneg d,abs_nonneg r⁻¹]

include hr
theorem phi_pos : 0 < phi r d := by unfold phi; positivity

theorem inv_le_phi : r⁻¹ ≤ phi r d := by
  unfold phi
  exact (sqrt_sq (inv_nonneg.mpr hr.le)).symm.le.trans
    (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem unit : n r d ^ 2 + m r d ^ 2 = 1 := by
  rw [n,m,div_pow,div_pow,← add_div,← phi_sq,div_self (pow_ne_zero _ (phi_pos hr d).ne')]

theorem n_bound : |n r d| ≤ 1 := by
  rw [n,abs_div,abs_of_pos (phi_pos hr d),div_le_iff₀ (phi_pos hr d),one_mul]
  exact abs_le_phi r d

theorem m_mem : m r d ∈ Ioc 0 1 :=
  ⟨div_pos (inv_pos.mpr hr) (phi_pos hr d),(div_le_one (phi_pos hr d)).mpr (inv_le_phi hr d)⟩

theorem curvature_pos : 0 < curvature r d :=
  div_pos (pow_pos (m_mem hr d).1 _) (phi_pos hr d)

theorem curvature_le : curvature r d ≤ r := by
  rw [curvature,div_le_iff₀ (phi_pos hr d)]
  have a := mul_le_mul_of_nonneg_left (inv_le_phi hr d) hr.le
  rw [mul_inv_cancel₀ hr.ne'] at a
  exact (le_of_add_le_of_nonneg_right (unit hr d).le (sq_nonneg _)).trans a

theorem dm_sq : |dm r d| ^ 2 ≤ r * curvature r d := by
  rw [sq_abs,dm,div_pow,neg_sq,mul_pow,curvature,← mul_div_assoc]
  have p := phi_pos hr d
  have a := mul_le_mul_of_nonneg_left (inv_le_phi hr d) hr.le
  rw [mul_inv_cancel₀ hr.ne'] at a
  have b : n r d ^ 2 ≤ r * phi r d :=
    (le_of_add_le_of_nonneg_left (unit hr d).le (sq_nonneg _)).trans a
  rw [div_le_div_iff₀ (by positivity) p]
  convert mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg (m r d)) p.le) using 1 <;> ring

end Column.Change
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
