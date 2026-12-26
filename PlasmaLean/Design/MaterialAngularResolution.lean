/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.AngularWallDegree
public import PlasmaLean.Design.InflowPressureLayer
import Mathlib.Tactic

/-! # Resolving angular structure at a pressure-bearing material

The angular heat test weights the polar marginal by kinetic energy times
speed. The independent specular curvature test weights it by scalar pressure.
The two marginals generally differ.
-/

public section
noncomputable section

namespace PlasmaLean.Design.MaterialAngularResolution

open MeasureTheory Set
open PlasmaLean.Design.AngularWallDegree

/-- A positive trigonometric polynomial has a peak at most the number
of equally spaced samples times its exact angular mean, when those samples
integrate its nonconstant frequencies to zero. -/
theorem sample_peak {n : ℕ} (f : Fin n → ℝ) (i : Fin n) {mean : ℝ}
    (nonnegative : ∀ j, 0 ≤ f j) (sampling : ∑ j, f j = n * mean) : f i ≤ n * mean := by
  rw [← sampling]
  exact Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)

/-- A nonnegative distribution of effective inertial mass and speed has
second moment cubed at most mass times squared third moment. The two
Cauchy inequalities use powers (0,1) and (1/2,3/2) of the speed. -/
theorem inertial_moment {m v₁ v₂ v₃ : ℝ}
    (cs₁ : v₁ ^ 2 ≤ m * v₂) (cs₂ : v₂ ^ 2 ≤ v₁ * v₃) (pos : 0 < v₂) :
    v₂ ^ 3 ≤ m * v₃ ^ 2 := by
  have h := pow_le_pow_left₀ (sq_nonneg v₂) cs₂ 2
  have e := mul_le_mul_of_nonneg_right cs₁ (sq_nonneg v₃)
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [h, e]

/-- With the complete D/e density readings, the magnitude of the radial
kinetic-energy current (summed over directions) exceeds 60.91 GW/m². -/
theorem radial_power_lower {p m W : ℝ} (pressure : 480652 ≤ p)
    (mass : m ≤ 0.000202) (nonnegative : 0 ≤ W)
    (radial : (3 * p) ^ 3 ≤ m * (2 * W) ^ 2) : 6.091e10 < W := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 * 480652)
    (mul_le_mul_of_nonneg_left pressure (by norm_num : (0 : ℝ) ≤ 3)) 3
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * W)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) 2
  have upper := (mul_le_mul_of_nonneg_right mass (sq_nonneg (2 * W))).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  linarith

/-- Spin occupancy allows a separate test when the two number densities
are free and only the stated upper bound on total inertia is available. -/
theorem occupancy_power_lower {p m W : ℝ} (pressure : 480652 ≤ p)
    (mass : m ≤ 0.52) (nonnegative : 0 ≤ W)
    (radial : (3 * p) ^ 3 ≤ m * (2 * W) ^ 2) : 1.2e9 < W := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 * 480652)
    (mul_le_mul_of_nonneg_left pressure (by norm_num : (0 : ℝ) ≤ 3)) 3
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * W)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) 2
  have upper := (mul_le_mul_of_nonneg_right mass (sq_nonneg (2 * W))).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  linarith

/-- The positive fraction retained by a polynomial-law approximation in
total variation is constrained by the measured gross power. -/
theorem heat_tail {C b q W Q moment : ℝ} (cap : 0 ≤ C) (radial : 0 ≤ W)
    (width : C * b = q) (tail : q * b / 2 ≤ moment) (flux : W * moment = 2 * Q) :
    W * q ^ 2 ≤ 4 * C * Q := by
  have e := mul_le_mul_of_nonneg_left tail (mul_nonneg cap radial)
  calc
    W * q ^ 2 = 2 * (C * W * (q * b / 2)) := by rw [← width]; ring
    _ ≤ 2 * (C * W * moment) := by linarith
    _ = 4 * C * Q := by linear_combination 2 * C * flux

/-- Complete cap-compliant radial-energy angular distributions exceed the
specified degrees even when the speeds have unrelated angular spectra. -/
theorem excluded_degrees {W Q : ℝ} (cap : Q ≤ 600) :
    (6.091e10 < W → ¬ W ≤ 4 * ((79730000 + 4) / (3.1415926 * 0.999999)) * Q) ∧
    (1.2e9 < W → ¬ W ≤ 4 * ((1570000 + 4) / (3.1415926 * 0.999999)) * Q) := by
  constructor <;> intro h bound <;> norm_num at bound <;> linarith

/-- No probability law of angular degree one million can approximate the
nominal heat-weighted marginal to total variation distance 0.88. -/
theorem million_degree_error {W Q q : ℝ} (power : 6.091e10 < W) (cap : Q ≤ 600)
    (distance : 0.12 ≤ q) : ¬ W * q ^ 2 ≤ 4 * ((1000000 + 4) / (3.1415926 * 0.999999)) * Q := by
  intro test
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.12) distance 2
  have e := (mul_le_mul_of_nonneg_right power.le (sq_nonneg q)).trans'
    (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ) ≤ 6.091e10))
  norm_num at test
  linarith

/-- A split at pitch b in (0,1] bounds the singular near-grazing functional.
The inputs are the regular, near, and far pieces of the half-interval integral. -/
theorem curvature_resolution {J regular near far ε K b : ℝ}
    (split : |J| ≤ 2 * (regular + near + far)) (smoothPart : regular ≤ 2 * ε)
    (inner : near ≤ K * b / 2) (outer : far ≤ 2 * ε * (1 / b - 1)) :
    |J| ≤ K * b + 4 * ε / b := by
  calc
    |J| ≤ 2 * (regular + near + far) := split
    _ ≤ 2 * (2 * ε + K * b / 2 + 2 * ε * (1 / b - 1)) := by linarith
    _ = K * b + 4 * ε / b := by ring

/-- At the optimal resolved pitch, the product of amplitude and curvature
sets an upper bound on the squared change in reflected pressure response. -/
theorem curvature_product {J ε K b : ℝ} (pos : 0 < b)
    (scale : K * b ^ 2 = 4 * ε) (bound : |J| ≤ K * b + 4 * ε / b) :
    J ^ 2 ≤ 16 * ε * K := by
  have h : 4 * ε / b = K * b := (div_eq_iff pos.ne').mpr (by nlinarith only [scale])
  rw [h] at bound
  have sq := pow_le_pow_left₀ (abs_nonneg J) bound 2
  rw [sq_abs] at sq
  nlinarith only [sq, congrArg (fun y : ℝ => 4 * K * y) scale]

/-- An error envelope too small in this product cannot remove the material
curvature obstruction of the centered analytic launch. -/
theorem notch_resolution_price {δ ε K : ℝ} (needed : 2e33 < |δ|)
    (resolution : δ ^ 2 ≤ 16 * ε * K) : 2.5e65 < ε * K := by
  have h := pow_lt_pow_left₀ needed (by norm_num : 0 ≤ (2e33:ℝ)) (by decide : 2 ≠ 0)
  rw [sq_abs] at h
  linarith

end PlasmaLean.Design.MaterialAngularResolution
