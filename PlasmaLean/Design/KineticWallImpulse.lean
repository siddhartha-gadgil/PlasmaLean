/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WallPressureFieldBudget
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vertical particle momentum in the original shaped vessel

The third trace pressure and normal wall pressure are independent observables.
At a fixed guide with zero total particle force the vertical stress imbalance
has to be stored as a change in the vertical moment of kinetic momentum.
-/

public section
noncomputable section
namespace PlasmaLean.Design.KineticWallImpulse
open MeasureTheory Set

/-- The occupation bound uses the scalar pressure; the support inequality
uses the normal stress. Their two arguments may differ arbitrarily. -/
theorem normal_fraction {p P Q M : ℝ} (floor : 429000 ≤ p) (power : Q ≤ 600)
    (mass : M ≤ WallPressureFieldBudget.inertiaTrial 165000 p)
    (traceLaw : ∀ u : ℝ, 0 ≤ u → 3 * u * P - u ^ 3 * M ≤ 8 * Q) :
    P < 0.000323 * p := by
  have envelope := mass.trans (WallPressureFieldBudget.inertia_trials (by linarith : 0 ≤ p)).1
  linarith only [envelope, traceLaw 18 (by norm_num), floor, power]

/-- The same estimate survives spatial and temporal averaging. The scalar
and normal stresses remain separate even inside the integral. -/
theorem average_normal_fraction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (p P Q : X → ℝ) (hp : Integrable p μ)
    (hP : Integrable P μ) (hQ : Integrable Q μ)
    (floor : 429000 ≤ ∫ x, p x ∂μ) (power : (∫ x, Q x ∂μ) ≤ 600)
    (point : ∀ᵐ x ∂μ, 54 * P x - 18 ^ 3 * (0.197 + 6.07e-7 * p x) ≤ 8 * Q x) :
    (∫ x, P x ∂μ) < 0.000323 * ∫ x, p x ∂μ := by
  have hi : Integrable (fun x => 0.197 + 6.07e-7 * p x) μ :=
    (integrable_const _).add (hp.const_mul _)
  have h := integral_mono_ae ((hP.const_mul 54).sub (hi.const_mul (18 ^ 3))) (hQ.const_mul 8) point
  simp only [Pi.sub_apply, integral_sub (hP.const_mul 54) (hi.const_mul (18 ^ 3)),
    integral_const_mul, integral_add (integrable_const 0.197) (hp.const_mul 6.07e-7),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith only [h, floor, power]

/-- Outward-round the graph geometry, using the true volume density
and surface Jacobian bounds in minor-radius units. -/
theorem geometric_constants :
    (0.359 : ℝ) < (0.60 ^ 2 * 0.9999999) / (1.00034 ^ 2 * 1.0000001) ∧
    (2 * 1.00034 ^ 2 * 1.0000001 * 1.0002 : ℝ) / (0.99966 ^ 2 * 0.9999999) < 2.02 ∧
    (1 + (0.00136 / 0.99966) ^ 2 + (0.01768 / 0.9999999) ^ 2 : ℝ) < 1.0002 ^ 2 ∧
    (2 * 1.00034 ^ 2 * 1.0000001 : ℝ) / (0.99966 ^ 2 * 0.9999999) *
        (0.00136 / 0.99966) ^ 2 / 4 < 0.000001 := by norm_num

/-- The negative part of the vertical boundary weight costs only second
order in the poloidal derivative of the wall graph. -/
theorem vertical_graph_weight {a s c : ℝ} (unit : c ^ 2 ≤ 1) :
    -(a ^ 2 / 4) ≤ s ^ 2 - a * s * c := by
  have bound := mul_le_mul_of_nonneg_left unit (sq_nonneg a)
  nlinarith only [bound, sq_nonneg (2 * s - a * c)]

/-- The normalized vertical impulse rate, using only the positive core
fraction, positivity of the other vertical stresses, the full wall area
bound and the anisotropic wall fraction. -/
theorem impulse_rate {p η bulk wall rate : ℝ}
    (hot : 0.359 * η * p ≤ bulk) (traction : wall ≤ 2.02 * (0.00035 * p))
    (balance : rate = bulk - wall) :
    (0.359 * η - 0.000707) * p ≤ rate := by linarith

/-- Even three thousandths of the scalar pressure in the core's vertical
direction strictly raises the signed impulse. -/
theorem stationary_excluded {p η rate : ℝ} (hp : 0 < p) (core : 0.003 ≤ η)
    (weak : (0.359 * η - 0.000707) * p ≤ rate) : 0 < rate := by
  have coeff : 0 < 0.359 * η - 0.000707 := by linarith
  exact (mul_pos coeff hp).trans_le weak

/-- With a pointwise heat bound use the exact positive boundary weight.
One thousandth in the vertical direction already suffices. -/
theorem pointwise_stationary_excluded {p η bulk wall : ℝ} (hp : 0 < p)
    (core : 0.001 ≤ η) (hot : 0.359 * η * p ≤ bulk)
    (traction : wall ≤ 1.000001 * (0.000323 * p)) : wall < bulk := by
  have h := mul_le_mul_of_nonneg_right core hp.le
  linarith

/-- Fundamental theorem for the signed vertical momentum moment on a
positive interval. The hypothesis is the actual kinetic weak-balance rate. -/
theorem gate_impulse {J rate : ℝ → ℝ} {T lo : ℝ} (time : 0 ≤ T)
    (derivative : ∀ t ∈ uIcc 0 T, HasDerivAt J (rate t) t)
    (intg : IntervalIntegrable rate volume 0 T)
    (push : ∀ t ∈ Icc 0 T, lo ≤ rate t) :
    lo * T ≤ J T - J 0 := by
  have lower := intervalIntegral.integral_mono_on time intervalIntegrable_const intg push
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative intg] at lower
  simpa [mul_comm] using lower

/-- Cauchy–Schwarz for the signed vertical velocity on the finite
relativistic inertia measure. Spatial height can be included in the
observable, as required for the vessel moment. -/
theorem moment_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Integrable u μ) (hu₂ : Integrable (fun x => u x ^ 2) μ)
    {M g P : ℝ} (mass : μ.real univ = M) (pos : 0 < M)
    (first : (∫ x, u x ∂μ) = g) (second : (∫ x, u x ^ 2 ∂μ) = P) :
    g ^ 2 ≤ M * P := by
  have h : 0 ≤ ∫ x, M ^ 2 * u x ^ 2 - (2 * M * g) * u x + g ^ 2 ∂μ :=
    integral_nonneg (fun x => by
      change 0 ≤ M ^ 2 * u x ^ 2 - (2 * M * g) * u x + g ^ 2
      nlinarith only [sq_nonneg (M * u x - g)])
  have diff : Integrable (fun x => M ^ 2 * u x ^ 2 - (2 * M * g) * u x) μ :=
    (hu₂.const_mul _).sub (hu.const_mul _)
  rw [integral_add diff (integrable_const _), integral_sub (hu₂.const_mul _) (hu.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mass, first, second] at h
  by_contra! hn
  nlinarith only [h, mul_pos pos (sub_pos.mpr hn)]

/-- A volume-averaged kinetic inertia transports a limited endpoint
moment. The normalized impulse is bounded by minor scale times the
momentum budget in Pa s/m. -/
theorem endpoint_scales {p M : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ M) (measured : p ≤ 481000) :
    (M ≤ 5e-7 → 1.001 * Real.sqrt (3 * M * p) < 0.8503) ∧
    (M ≤ 0.197 + 6.07e-7 * p → 1.001 * Real.sqrt (3 * M * p) < 840.83) := by
  have root := Real.sq_sqrt (show 0 ≤ 3 * M * p by positivity)
  constructor
  · intro hM
    have bound : 3 * M * p ≤ 3 * (5e-7 : ℝ) * 481000 := by gcongr
    nlinarith only [root, bound, Real.sqrt_nonneg (3 * M * p)]
  · intro hM
    have small : M ≤ 0.488967 := by linarith
    have bound : 3 * M * p ≤ 3 * (0.488967 : ℝ) * 481000 := by gcongr
    nlinarith only [root, bound, Real.sqrt_nonneg (3 * M * p)]

/-- Half a 1.5 second isotropic-core impulse must fit at at least one
endpoint. Tight gas-inertia data and the alternative occupation-only
bound yield separate necessary minor scales. -/
theorem pulse_sizes {ell J₀ J₁ : ℝ}
    (push : (0.359 - 0.000707) * 429000 * 1.5 ≤ J₁ - J₀) :
    (|J₀| ≤ 0.8503 * ell → |J₁| ≤ 0.8503 * ell → 135500 < ell) ∧
    (|J₀| ≤ 840.83 * ell → |J₁| ≤ 840.83 * ell → 137 < ell) := by
  constructor <;> intro a b <;> linarith [neg_le_abs J₀, le_abs_self J₁]

end PlasmaLean.Design.KineticWallImpulse
