/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Absorbing the differentiated first harmonic at the inverse-cube rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

variable {α R B r M W : ℝ}

theorem absorb (a : 0 < α) (l : 0 < r) (u : r ≤ R)
    (w : 0 ≤ W) (b : |M| * r^2 ≤ 3 * W) (X Y : ℝ) {e : ℝ} (j : |e| ≤ r*B) :
    |M * e * Y * X| ≤ (W * (α/r^3) * X^2 + 9*B^2*R/α * (W*Y^2))/2 := by
  have bp : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans j) l
  have k : |M| * |e| ≤ 3*W*B/r := by
    rw [le_div_iff₀ l]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j
      (abs_nonneg M)) l.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right b bp]
  rw [abs_mul,abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k
    (abs_nonneg Y)) (abs_nonneg X)).trans ?_
  have m := mul_nonneg w (sq_nonneg (α*|X|-3*B*r^2*|Y|))
  have d := mul_le_mul_of_nonneg_left u
      (show 0 ≤ 9*B^2*W*Y^2*r^3 by positivity)
  field_simp
  linear_combination (norm := (ring_nf; simp only [sq_abs]; ring_nf; exact le_rfl)) m + d

def dissipation (α : ℝ) (W f : Y → ℝ) (y : Y) :=
  W y * (α/‖y.2‖^3) * ∑ i, rotation i f y ^ 2

def flux (M f : Y → ℝ) (E : ℝ → Space) (y : Y) :=
  ∑ i, M y * ⟪axisVelocity i y.2,E y.1⟫ * f y * rotation i f y

variable {A L f : Y → ℝ} {E : ℝ → Space}

theorem point (a : 0 < α) (p : 0 ≤ R) (y : Y) (b : ‖E y.1‖ ≤ B)
    (w : 0 ≤ L y) (m : |A y| * ‖y.2‖^2 ≤ 3*L y)
    (cap : A y ≠ 0 → ‖y.2‖ ≤ R) :
    |flux A f E y| ≤
      (dissipation α L f y + 27*B^2*R/α * (L y * f y^2))/2 := by
  have j : 0 ≤ dissipation α L f y := by unfold dissipation; positivity
  by_cases z : A y = 0
  · simp only [flux,z,zero_mul,Finset.sum_const_zero,abs_zero]
    positivity
  by_cases h : y.2 = 0
  · have q (i : Fin 3) : axisVelocity i y.2 = 0 := by
      rw [h]
      ext k
      fin_cases i <;> fin_cases k <;> simp [axisVelocity]
    simp only [flux,q,inner_zero_left,mul_zero,zero_mul,Finset.sum_const_zero,abs_zero]
    positivity
  have l (i : Fin 3) : |⟪axisVelocity i y.2,E y.1⟫| ≤ ‖y.2‖*B :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (axisVelocity_le _ _) b (norm_nonneg _) (norm_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => absorb a (norm_pos_iff.mpr h) (cap z) w m
      (rotation i f y) (f y) (l i)).trans_eq ?_)
  simp only [Fin.sum_univ_three,dissipation]
  ring

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
