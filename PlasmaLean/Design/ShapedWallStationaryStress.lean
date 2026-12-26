/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

/-!
# Positive stationary stress with a biaxial material trace

The limiting periodic cylinder carries a smooth divergence-free tensor with
constant trace and positive, separately prescribed radial and wall-tangent
pressures. N-349 continues this tensor to the original weakly shaped wall by
a trace-free conformal-strain correction.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ShapedWallStationaryStress
open MeasureTheory Set

/-- The cylindrical divergence equation in conservative form, through the
axis as well as at the wall. Here the physical exponent is even. -/
theorem radial_stress_balance (c d : ℝ) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => x * (c + d * x ^ m))
      (c + (m + 1 : ℝ) * d * r ^ m) r := by
  convert (((hasDerivAt_id' r).const_mul c).add ((hasDerivAt_pow (m + 1) r).const_mul d)) using 1
  · ext x
    simp only [pow_succ, Pi.add_apply]
    ring
  · simp
    ring

/-- A positive center value and a thin enough radial transition give any
strictly positive biaxial wall triple with larger meridional pressure. -/
theorem wall_parameters {p n t m : ℝ} (normal : 0 < n) (order : n < t)
    (thin : (t - n) / n < m) (room : n + t < 3 * p) :
    let d := (t - n) / m
    let c := n - d
    0 < c ∧ 0 < d ∧ c + d = n ∧ c + (m + 1) * d = t ∧ 0 < 3 * p - n - t := by
  dsimp
  have hm : 0 < m := (div_pos (sub_pos.mpr order) normal).trans thin
  have hd : (t - n) / m < n := (div_lt_iff₀ hm).mpr (by
    linarith only [(div_lt_iff₀ normal).mp thin])
  refine ⟨sub_pos.mpr hd, div_pos (sub_pos.mpr order) hm, by ring, ?_, by linarith⟩
  field_simp
  ring

/-- Positivity of the three eigenvalues on the entire disk follows from
the smallest transverse value at the center and the axial value at the edge. -/
theorem positive_stress {p c d : ℝ} (center : 0 < c) (rise : 0 ≤ d)
    (m : ℕ) (edge : 0 < 3 * p - (c + d) - (c + (m + 1 : ℝ) * d))
    {r : ℝ} (axis : 0 ≤ r) (wall : r ≤ 1) :
    let radial := c + d * r ^ m
    let meridional := c + (m + 1 : ℝ) * d * r ^ m
    0 < radial ∧ 0 < meridional ∧ 0 < 3 * p - radial - meridional := by
  dsimp
  have powBound := pow_le_one₀ axis wall (n := m)
  have hr := mul_le_mul_of_nonneg_left powBound rise
  have ht := mul_le_mul_of_nonneg_left powBound
    (show 0 ≤ (m + 1 : ℝ) * d by positivity)
  exact ⟨by positivity, by positivity, by linarith⟩

/-- A high but finite even exponent concentrates the second transverse
pressure near the wall. Both transverse core stresses can be tiny. -/
theorem core_example {r : ℝ} (axis : 0 ≤ r) (core : r ≤ 0.60) :
    0.01 + 240000 * r ^ 48000000 < 0.011 := by
  have unit : r ≤ 1 := by linarith
  have small : r ^ 48000000 ≤ r ^ 40 :=
    pow_le_pow_of_le_one axis unit (by norm_num)
  have power : r ^ 40 ≤ (0.60 : ℝ) ^ 40 := by gcongr
  linarith

/-- The conformal strain's symbol on a unit covector in the third direction.
This displays its strong ellipticity with a uniform constant. -/
theorem conformal_symbol (x y z : ℝ) :
    (-z / 3) ^ 2 + (-z / 3) ^ 2 + (2 * z / 3) ^ 2 + 2 * (x / 2) ^ 2 + 2 * (y / 2) ^ 2 =
      (x ^ 2 + y ^ 2 + z ^ 2) / 2 + z ^ 2 / 6 := by ring

/-- A periodic scalar quadratic is independent of the axial variable.
This applies componentwise to the Euclidean conformal Killing polynomial
on the universal cover of the limiting cell. -/
theorem axial_periodicity {a b c L : ℝ} (period : 0 < L)
    (periodic : ∀ s : ℝ, a * (s + L) ^ 2 + b * (s + L) + c = a * s ^ 2 + b * s + c) :
    a = 0 ∧ b = 0 := by
  have h₀ := periodic 0
  have h₁ := periodic 1
  have prod : a * L = 0 := by nlinarith only [h₀, h₁]
  have ha := (mul_eq_zero.mp prod).resolve_right period.ne'
  obtain ⟨rfl⟩ := ha
  have prod' : b * L = 0 := by nlinarith only [h₀]
  exact ⟨rfl, (mul_eq_zero.mp prod').resolve_right period.ne'⟩

/-- The half-turn reverses both surviving tangent conformal fields of
the flat periodic tube: its axial translation and disk rotation. -/
theorem no_invariant_kernel {translation rotation : ℝ}
    (translate : translation = -translation) (rotate : rotation = -rotation) :
    translation = 0 ∧ rotation = 0 := by constructor <;> linarith

/-- The limiting conformal Korn estimate persists under a small metric
change on the fixed space of tangent, half-turn-invariant vector fields. -/
theorem perturbation_coercivity {C error u base varied : ℝ}
    (coercive : C * u ≤ base) (deviation : base ≤ varied + error * u)
    (small : error ≤ C / 2) (norm : 0 ≤ u) :
    C / 2 * u ≤ varied := by
  linarith only [coercive, deviation, mul_le_mul_of_nonneg_right small norm]

/-- A trace-free additive correction preserves the scalar pressure
exactly; a uniform lower eigenvalue margin preserves positive stress. -/
theorem correction_margin {p r t s er et es eig e : ℝ}
    (trace : r + t + s = 3 * p) (free : er + et + es = 0)
    (norm : |e| < eig) :
    r + er + (t + et) + (s + es) = 3 * p ∧ 0 < eig + e := by
  constructor
  · linarith
  · linarith [abs_lt.mp norm |>.1]

/-- On the geometric central circle the toroidal diagonal of a symmetric
gradient integrates to the mean radial vector component divided by the
major radius. The derivative hypothesis is the circle chain rule. -/
theorem circle_lever {R : ℝ} (tangent toroidal radial : ℝ → ℝ)
    (periodic : tangent (2 * Real.pi) = tangent 0)
    (deriv : ∀ x ∈ uIcc 0 (2 * Real.pi),
      HasDerivAt tangent (R * toroidal x - radial x) x)
    (ht : IntervalIntegrable toroidal volume 0 (2 * Real.pi))
    (hr : IntervalIntegrable radial volume 0 (2 * Real.pi)) :
    R * (∫ x in 0..(2 * Real.pi), toroidal x) = ∫ x in 0..(2 * Real.pi), radial x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv ((ht.const_mul R).sub hr)
  rw [intervalIntegral.integral_sub (ht.const_mul R) hr, intervalIntegral.integral_const_mul,
    periodic, sub_self] at h
  linarith

end PlasmaLean.Design.ShapedWallStationaryStress
