/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConservativeEdgeTrace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Thermal grazing strips with exact relativistic moment correction

The moment matrix uses particle count, kinetic energy and scalar pressure.
All scalar energies in its columns are expressed in the same units.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GrazingThermalTrace
open Matrix MeasureTheory Filter
open scoped Topology

/-- Scalar pressure per particle of kinetic energy `K` and rest energy `m`. -/
def stress (m K : ℝ) : ℝ := K * (K + 2 * m) / (3 * (K + m))

def shellMatrix (m a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; a, b, c; stress m a, stress m b, stress m c]

/-- Relativistic curvature gives a strictly signed determinant, even for cold packets. -/
theorem shell_determinant {m a b c : ℝ} (mass : 0 < m) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (shellMatrix m a b c).det =
      -(m ^ 2 * (b - a) * (c - a) * (c - b)) / (3 * (a + m) * (b + m) * (c + m)) := by
  rw [Matrix.det_fin_three]
  simp [shellMatrix, stress, Matrix.of_apply]
  field_simp [ne_of_gt (add_pos_of_nonneg_of_pos ha mass),
    ne_of_gt (add_pos_of_nonneg_of_pos hb mass),
    ne_of_gt (add_pos_of_nonneg_of_pos hc mass)]
  ring

theorem shell_determinant_neg {m a b c : ℝ} (mass : 0 < m) (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) : (shellMatrix m a b c).det < 0 := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hc : 0 ≤ c := hb.trans hbc.le
  rw [shell_determinant mass ha hb hc]
  apply div_neg_of_neg_of_pos
  · apply neg_neg_of_pos
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos mass) (sub_pos.mpr hab))
      (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc)
  · positivity

/-- One fixed set of three smooth packets repairs the three moments simultaneously. -/
theorem three_packets (A : Matrix (Fin 3) (Fin 3) ℝ) (rank : A.det ≠ 0)
    (desired : Fin 3 → ℝ) : A *ᵥ (A⁻¹ *ᵥ desired) = desired := by
  simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr rank)]

/-- A fixed inverse preserves small residuals, with its actual row norm as constant. -/
theorem small_correction (A : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ)
    (i : Fin 3) {η : ℝ} (small : ∀ j, |r j| ≤ η) :
    |(A⁻¹ *ᵥ r) i| ≤ (∑ j, |A⁻¹ i j|) * η := by
  change |∑ j, A⁻¹ i j * r j| ≤ _
  calc
    _ ≤ ∑ j, |A⁻¹ i j * r j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A⁻¹ i j| * η := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (small j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Removing weighted residuals by shrinking the strip, the global floor, and the radial tail. -/
theorem weighted_replacement_tends_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : ℕ → X → ℝ) (base : X → ℝ)
    (meas : ∀ k, AEStronglyMeasurable (fun x => a k x * base x) μ)
    (finite : Integrable (fun x => |base x|) μ)
    (size : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ 1)
    (offStrip : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a k x * base x ∂μ) atTop (𝓝 0) := by
  have bound : ∀ k, ∀ᵐ x ∂μ, ‖a k x * base x‖ ≤ |base x| := by
    intro k
    filter_upwards [size k] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_right hx (abs_nonneg (base x))
  have vanishes : ∀ᵐ x ∂μ, Tendsto (fun k => a k x * base x) atTop (𝓝 0) := by
    filter_upwards [offStrip] with x hx
    simpa using hx.mul_const (base x)
  simpa using tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k x => a k x * base x) (f := fun _ => (0 : ℝ)) (fun x => |base x|)
    meas finite bound vanishes

/-- Exact strip and high-radius equality survive the entire pressure interpolation. -/
theorem thermal_through_interpolation {x y M w : ℝ} (hx : x = M) (hy : y = M) :
    ConservativeEdgeTrace.blend w x y = M := by
  rw [hx, hy, ConservativeEdgeTrace.fixed_moment]

theorem temperature_window {θ Dₑ Dᵢ u : ℝ} (uLow : 299.6 < u) (uHigh : u < 300)
    (matched : u = 3 * θ + Dₑ + Dᵢ) (en : 0 ≤ Dₑ) (dn : 0 ≤ Dᵢ)
    (eMax : Dₑ ≤ 15 * 100 ^ 2 / (8 * 510000 - 6 * 100))
    (dMax : Dᵢ ≤ 15 * 100 ^ 2 / (8 * 1800000000 - 6 * 100)) :
    99.85 < θ ∧ θ < 100 := by constructor <;> linarith

/-- Squaring the Gaussian occupation estimate avoids approximating fractional powers. -/
theorem target_cap {ratio : ℝ} (estimate : ratio ^ 2 ≤ (0.000353 / 99.85) ^ 3) :
    ratio < 1e-8 := by nlinarith

theorem repaired_heat {old new : ℝ} (margin : old < 470) (small : new ≤ old + 5) :
    new < 475 := by linarith

/-- For a thermal strip, angular integration over the incident hemisphere supplies the
factor `u²/4`. The N-416 radial subpopulation sets a necessary momentum aperture. -/
theorem aperture_limit {u heat : ℝ} (band : 11850 * 2.6e6 * u ^ 2 / 4 ≤ heat)
    (cap : heat ≤ 600) : u < 0.00028 := by nlinarith

theorem dimensional_aperture {ε r : ℝ} (rp : 0 < r) (rMax : r < 6.84e-24)
    (limited : min 1 (ε / r) < 0.00028) : ε < 1.92e-27 := by
  rcases lt_or_ge (ε / r) 1 with h | h
  · rw [min_eq_right h.le] at limited
    have e := (div_lt_iff₀ rp).mp limited
    linarith
  · rw [min_eq_left h] at limited
    norm_num at limited

end PlasmaLean.Design.GrazingThermalTrace
