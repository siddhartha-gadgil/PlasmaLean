/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ThirdReflection
import Mathlib.Tactic

/-! # Separating three curvature responses by two wall harmonics -/

public section
namespace PlasmaLean.Design.ThirdWallRank

open Filter Topology

/-- Comparison of the positive radial series at arguments one and three.
The scaled term is (4k-1) times the kth normalized Bessel summand. -/
theorem tail_ratio {k : ℝ} (hk : 1 ≤ k) :
    4 * (4 * (k + 1) - 1) ≤ (4 * k - 1) * (4 * (k + 1) * (k + 2)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg k)]

/-- A factor of at most one quarter bounds the entire positive tail. -/
theorem radial_tail {a : ℕ → ℝ} {s : ℝ} (first : a 0 = 3 / 8)
    (step : ∀ n, a (n + 1) ≤ a n / 4) (sum : HasSum a s) : s ≤ 1 / 2 := by
  have bound (n : ℕ) : a n ≤ (3 / 8 : ℝ) * (1 / 4) ^ n := by
    induction n with
    | zero => simp [first]
    | succ n ih =>
      rw [pow_succ]
      linarith [step n]
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 < 1)).mul_left (3 / 8 : ℝ)
  have h := hasSum_le bound sum geom
  norm_num at h
  exact h

/-- The two radial logarithmic derivatives straddle 3/2, so the normalized
magnetic amplitudes cannot coincide. -/
theorem radial_separation {r₁ r₃ : ℝ} (pos : 0 < r₁)
    (low : r₁ < 3 / 2) (high : 3 / 2 < r₃) :
    8 + 6 / r₃ < 8 + 6 / r₁ :=
  add_lt_add_right (div_lt_div_of_pos_left (by norm_num) pos (low.trans high)) _

/-- Linearized magnetic coefficient after the constant tube contribution
has been removed. Here a is the wall amplitude and f the potential amplitude. -/
theorem first_mode (n a f : ℝ) :
    (-n ^ 2 * a + 6 * n * f) - 9 * (-n ^ 2 * a) =
      8 * n ^ 2 * a + 6 * n * f := by ring

/-- The leading determinant of the mean and two normalized mode tests. -/
theorem principal_minor {x y a b : ℝ} (different : y < x)
    (ha : a ≠ 0) (hb : b ≠ 0) : a * (b * y) - b * (a * x) ≠ 0 := by
  rw [show a * (b * y) - b * (a * x) = a * b * (y - x) by ring]
  exact mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr different.ne)

/-- Mean subtraction is exact on each perturbed wall, so coefficients of
a possible dependence may vary arbitrarily with the shaping parameter. -/
theorem remove_mean {x y z a b c d e f : ℝ}
    (mean : a * x + b * y + c * z = 0)
    (mode : d * x + e * y + f * z = 0) :
    (a * e - d * b) * y + (a * f - d * c) * z = 0 := by
  linear_combination a * mode - d * mean

theorem eventually_independent {ι : Type*} {l : Filter ι}
    {a b c d : ι → ℝ} {A B C D : ℝ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D))
    (det : A * D - C * B ≠ 0) :
    ∀ᶠ i in l, ∀ y z : ℝ,
      a i * y + b i * z = 0 → c i * y + d i * z = 0 → y = 0 ∧ z = 0 := by
  filter_upwards [((ha.mul hd).sub (hc.mul hb)).eventually_ne det] with i hi
  intro y z h₁ h₂
  change a i * d i - c i * b i ≠ 0 at hi
  constructor
  · apply (mul_eq_zero.mp (show (a i * d i - c i * b i) * y = 0 by
      linear_combination d i * h₁ - b i * h₂)).resolve_left hi
  · apply (mul_eq_zero.mp (show (a i * d i - c i * b i) * z = 0 by
      linear_combination a i * h₂ - c i * h₁)).resolve_left hi

/-- Independence forces the regular angular moment to vanish, contrary
to the inertia and heat bound for the same wall trace. -/
theorem no_retuning {x y b : ℝ} (negative : b < -3e11)
    (cube : 5 * x + 3 * (2 * b) + 3 * y = 0)
    (gaussian : -12 * x + 20 * (2 * b) = 0)
    (magnetic : y = 0) : False := by linarith

/-- For a zero-count even second normal correction E, the time trace
changes by a multiple of u² E. Its curvature response equals precisely
the second angular moment of E. -/
theorem changed_trace {E dE : ℝ → ℝ} (hE : Continuous E) (hd : Continuous dE)
    (deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt E (dE u) u)
    (mass : (∫ u in (-1 : ℝ)..1, E u) = 0) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (2 * E u + u * dE u)) =
      ∫ u in (-1 : ℝ)..1, u ^ 2 * E u := by
  rw [InflowPressureLayer.centered_angular_moment deriv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [add_mul, one_mul]
  rw [intervalIntegral.integral_add (hE.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mass, zero_add]

/-- The required local correction is finite when mean curvature is nonzero. -/
theorem cancel_surface_slope {κ : ℝ} (curved : κ ≠ 0) (slope : ℝ) :
    slope - κ / 2 * (2 * slope / κ) = 0 := by
  field_simp
  ring

end PlasmaLean.Design.ThirdWallRank
