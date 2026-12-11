/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConvexAngularPressure
public import PlasmaLean.Design.GrazingThermalTrace
import Mathlib.Tactic

/-! # Preserving the pressure and current derivatives at a specular material

Two angular redistributions on separated electron momentum shells have
zero spherical average. Their pressure and electric-current derivative
weights are independent because the ratio is proportional to squared radius.
-/

public section
noncomputable section
namespace PlasmaLean.Design.PressureMatchedEdge

open Set MeasureTheory

/-- The angular bump and its ordinary-angle compensator have exactly zero
mean at every sufficiently small scale. Here angular integration is over the
absolute normal cosine, which is uniform on [0,1] for spherical directions. -/
theorem angular_packet_zero (b β : ℝ → ℝ) (hb : Continuous b) (hβ : Continuous β)
    (supportB : Function.support b ⊆ Ioo 1 2) (one : ∫ u, b u = 1)
    (other : (∫ u in (0 : ℝ)..1, β u) = 1) {a : ℝ} (scale : a ∈ Ioc 0 0.1) :
    (∫ u in (0 : ℝ)..1, b (u / a) - a * β u) = 0 := by
  have aPos := scale.1
  have room : 2 ≤ 1 / a := (le_div_iff₀ aPos).mpr (by linarith [scale.2])
  have mass : (∫ u in (0 : ℝ)..(1 / a), b u) = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ 1 / a)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, one]
    intro x hx
    by_contra nonzero
    obtain ⟨lo, hi⟩ := supportB (Function.mem_support.mpr nonzero)
    exact hx ⟨by linarith, hi.le.trans room⟩
  have first : Continuous (fun u : ℝ => b (u / a)) := hb.comp (continuous_id.div_const a)
  have second : Continuous (fun u : ℝ => a * β u) := continuous_const.mul hβ
  rw [intervalIntegral.integral_sub (first.intervalIntegrable ..)
    (second.intervalIntegrable ..), intervalIntegral.integral_comp_div b aPos.ne',
    zero_div, mass, intervalIntegral.integral_const_mul, other]
  simp

/-- Fubini transfers the signed angular correction to the physical product of
radial and angular measures for any radial test function. -/
theorem shell_packet_moment {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (radial : X → ℝ) (angular : Y → ℝ) (zero : ∫ u, angular u ∂ν = 0) :
    (∫ z : X × Y, radial z.1 * angular z.2 ∂μ.prod ν) = 0 := by
  rw [integral_prod_mul, zero, mul_zero]

/-- A redistribution with zero spherical mean at every radius preserves each
integrable radial moment, including count, kinetic energy and trace pressure. -/
theorem radial_moment_unchanged {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (old change weight : X → ℝ) (neutral : change =ᵐ[μ] 0) :
    (∫ x, (old x + change x) * weight x ∂μ) = ∫ x, old x * weight x ∂μ := by
  apply integral_congr_ae
  filter_upwards [neutral] with x hx
  simp only [hx, Pi.zero_apply, add_zero]

/-- Moving equal angular mass from a fixed ordinary angle into a narrow band
changes its inverse-square angular moment by a positive amount of order 1/a. -/
theorem angular_leverage {a B C : ℝ} (small : a ∈ Ioc 0 0.1) (first : 0.25 ≤ B)
    (second : C ≤ 9) : 0.16 / a ≤ B / a - a * C := by
  have h := small.1
  have den : B / a * a = B := div_mul_cancel₀ B h.ne'
  have sq := sq_le_sq' (by linarith : -(0.1 : ℝ) ≤ a) small.2
  apply (div_le_iff₀ h).mpr
  nlinarith only [den, sq, first, mul_le_mul_of_nonneg_left second (sq_nonneg a)]

/-- The ratio of the two radial derivative weights lies between the squared
radii in each packet. Strictly separated packets give a nonsingular system. -/
theorem shell_determinant {P₁ J₁ P₂ J₂ lo hi : ℝ} (j₁ : 0 < J₁)
    (j₂ : 0 < J₂) (order : lo < hi) (first : P₁ ≤ lo * J₁)
    (second : hi * J₂ ≤ P₂) : P₁ * J₂ < P₂ * J₁ := by
  have mid := mul_lt_mul_of_pos_right order (mul_pos j₁ j₂)
  linarith only [mul_le_mul_of_nonneg_right first j₂.le,
    mul_le_mul_of_nonneg_right second j₁.le, mid]

/-- After removing common positive radial factors the additional charge-derivative
row is z = r/V. The pressure row is proportional to z² minus the rest mass squared.
The three columns are independent at any three ordered electron momenta. -/
theorem charge_current_pressure_determinant {a b c m : ℝ} (ab : a < b) (bc : b < c) :
    0 < ( !![1, 1, 1; a, b, c; a ^ 2 - m ^ 2, b ^ 2 - m ^ 2,
      c ^ 2 - m ^ 2] : Matrix (Fin 3) (Fin 3) ℝ).det := by
  have det : ( !![1, 1, 1; a, b, c; a ^ 2 - m ^ 2, b ^ 2 - m ^ 2,
      c ^ 2 - m ^ 2] : Matrix (Fin 3) (Fin 3) ℝ).det = (b - a) * (c - a) * (c - b) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply]
    ring
  rw [det]
  exact mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))) (sub_pos.mpr bc)

/-- Cancel both endpoint residuals by two signed packet coefficients. The
same angular factor multiplies both current and pressure contributions. -/
theorem cancel_both (P₁ J₁ P₂ J₂ pressure current leverage : ℝ)
    (independent : P₁ * J₂ < P₂ * J₁) (nonzero : leverage ≠ 0) :
    ∃ u v : ℝ,
      pressure + leverage * (u * P₁ + v * P₂) = 0 ∧
      current + leverage * (u * J₁ + v * J₂) = 0 := by
  let det := P₂ * J₁ - P₁ * J₂
  have d : det ≠ 0 := ne_of_gt (sub_pos.mpr independent)
  refine ⟨(pressure * J₂ - current * P₂) / (leverage * det),
    (current * P₁ - pressure * J₁) / (leverage * det), ?_, ?_⟩ <;>
    field_simp [nonzero, d] <;> dsimp [det] <;> ring

/-- A fixed signed correction in the inverse-square moment can have vanishing
coefficient, preserving strict positivity and the occupation ceiling. -/
theorem coefficient_size {a leverage target : ℝ} (positive : 0 < a)
    (price : 0.16 / a ≤ leverage) :
    |target / leverage| ≤ |target| * (a / 0.16) := by
  have lower : 0.16 ≤ leverage * a := (div_le_iff₀ positive).mp price
  have pos : 0 < leverage := lt_of_lt_of_le (div_pos (by norm_num) positive) price
  rw [abs_div, abs_of_pos pos, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg target)
  apply (div_le_div_iff₀ pos (by norm_num : 0 < (0.16 : ℝ))).mpr
  linarith only [lower]

/-- For an affine pressure-parameter family, vanishing of the two corrected
endpoint jets gives vanishing at every time of the transported trace. -/
theorem all_times {w P₀ P₁ J₀ J₁ : ℝ} (p₀ : P₀ = 0) (p₁ : P₁ = 0)
    (j₀ : J₀ = 0) (j₁ : J₁ = 0) :
    (1 - w) * P₀ + w * P₁ = 0 ∧ (1 - w) * J₀ + w * J₁ = 0 := by
  simp [p₀, p₁, j₀, j₁]

end PlasmaLean.Design.PressureMatchedEdge
