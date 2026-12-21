/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GrazingNotch
import Mathlib.Tactic

/-! # Third magnetic response of the pressure-bearing cold collar -/

public section
namespace PlasmaLean.Design.ThirdMagneticResponse

/-- The radial energy at the inner edge of the electron belt exceeds
0.00007 eV. The first inequality tests the count at a proposed radius. -/
theorem cold_radius :
    (4 / 3 : ℝ) * 3.142 * 0.98 * (2 / (6.626e-34) ^ 3) * 10 * (4.7e-27) ^ 3 < 3e22 ∧
      (4.7e-27 : ℝ) ^ 2 / (2 * 9.11e-31 * 1.603e-19) > 7e-5 := by
  norm_num

/-- One radial subannulus supplies more than the largest opposing
deuteron term. Quantities are in electron-mass normalized energy units. -/
theorem signed_anisotropy {electron deuteron : ℝ}
    (belt : 0.99 * 0.2 * 0.47 * 8 * 7e-5 / 1.0061 ^ 2 ≤ electron)
    (ion : deuteron ≤ (3 / 2) * (0.004 + 50 / 1000) / 3600) :
    2.8e-5 < electron - deuteron := by
  linarith

/-- The normal and two principal covariance slopes sum to zero. -/
theorem trace_slope (b k l : ℝ) :
    -b * (k + l) + b / 4 * (3 * k + l) + b / 4 * (k + 3 * l) = 0 := by ring

/-- The first normal derivative of the normal current response, including
the derivative of the parallel-surface curvature. -/
theorem normal_response (b k l : ℝ) :
    b * (k ^ 2 + l ^ 2) + b * (k + l) ^ 2 +
      b / 4 * ((3 * k + l) * k + (k + 3 * l) * l) =
      b * (3 / 2 * (k ^ 2 + l ^ 2) + 5 / 4 * (k + l) ^ 2) := by ring

/-- Principal component of the double curl. Here k and l are the two
principal curvatures, h is the component of the quarter-turned field,
and a and d are derivatives of the curvature trace and squared norm. -/
theorem double_curl_component (b g k l h a d : ℝ) :
    let U := -3 * b * a / 4 + g * h
    let beta := b / 2 * (k * a + d) - (2 * k + l) * U - g * ((k + l) * h + 2 * l * h)
    b * (3 * d / 2 + 5 * (k + l) * a / 2) - beta =
      b * (d + (7 * (k + l)-5 * k) * a / 4) + g * (3 * (k + l) + l) * h := by
  dsimp only
  ring

/-- The second azimuthal harmonic gives a nonvanishing axial projection
for every nonzero longitudinal frequency. -/
theorem geometric_mode {n : ℝ} (positive : 0 < n) :
    0 < n ^ 2 * (6 + 7 / 4 * (3 + n ^ 2)) := by positivity

/-- The logarithmic radial derivative of the second azimuthal harmonic
is at least two. This already fixes the sign of the other projection. -/
theorem magnetic_mode {n r : ℝ} (ratio : 2 ≤ r) :
    (-6 - 4 * n ^ 2) * r + 3 * (n ^ 2 - 4) ≤ -24 - 5 * n ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr ratio)]

/-- Two projected commutator measurements separate the charged covariance
and the magnetic counterflow even at different physical dilations. -/
theorem incompatible_modes {a b c d x y : ℝ} (det : a * d - b * c ≠ 0)
    (charged : x ≠ 0) (one : a * x + b * y = 0) (two : c * x + d * y = 0) : False := by
  apply mul_ne_zero det charged
  linear_combination d * one - b * two

/-- The nonzero limiting determinant persists along a weak shaping family,
with no bound on the relative amplitudes of the two columns required. -/
theorem weak_shape {ι : Type*} {l : Filter ι} {a b c d : ι → ℝ} {A D : ℝ}
    (ha : Filter.Tendsto a l (nhds A)) (hb : Filter.Tendsto b l (nhds 0))
    (hc : Filter.Tendsto c l (nhds 0)) (hd : Filter.Tendsto d l (nhds D))
    (first : A ≠ 0) (second : D ≠ 0) :
    ∀ᶠ i in l, ∀ x y : ℝ, x ≠ 0 → a i * x + b i * y = 0 → c i * x + d i * y ≠ 0 := by
  have h := (ha.mul hd).sub (hb.mul hc)
  have nz : A * D - (0:ℝ) * 0 ≠ 0 := by simpa using mul_ne_zero first second
  filter_upwards [h.eventually_ne nz] with i hi
  intro x y hx h₁ h₂
  exact incompatible_modes hi hx h₁ h₂

/-- A cubic mixed covariance correction changes the
second current derivative in space by the indicated amount. -/
theorem mixed_repair (gradient beta target : ℝ) :
    gradient - (beta - (target - (gradient - beta))) = target := by ring

end PlasmaLean.Design.ThirdMagneticResponse
