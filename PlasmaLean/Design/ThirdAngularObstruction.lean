/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GrazingNotch
import Mathlib.Tactic

/-! # A third-order curvature test for the notched specular launch

The scalar normal slope of the second pressure derivative is fixed by the
wall trace of the second kinetic derivative.  A single angular sign change
near grazing is incompatible with vanishing slope at a strictly convex point.
-/

public section
namespace PlasmaLean.Design.ThirdAngularObstruction

open MeasureTheory

/-- A scalar product with the two tangential velocity derivatives.
The term from the normal derivative of the shape operator has already
contributed the negative squared norm on the left. -/
theorem tangential_transport (x y l m : ℝ) :
    -(x ^ 2 + y ^ 2) + (2 * x + l) * (x + l) + (2 * y + m) * (y + m) =
    x ^ 2 + y ^ 2 + 3 * (x * l + y * m) + l ^ 2 + m ^ 2 := by ring

/-- Average over the two tangential signs of the momentum. -/
theorem cubic_reversal (a d : ℝ) :
    ((a + d) ^ 3 + (a - d) ^ 3) / 2 = a ^ 3 + 3 * a * d ^ 2 := by ring

/-- After azimuthal averaging the constant squared magnetic vector gives
twice the mean squared projection.  Here x is squared normal cosine. -/
theorem angular_reduction (x k a c d f magneticSq : ℝ) (hx : x ≠ 0) :
    let w := 1 - x
    k * x * (w * c + 2 * d ^ 2) + w ^ 2 * a * c + w * a * magneticSq + w * d * f +
      k * (w ^ 2 - 4 * x * w) * a ^ 2 + k * (w - 2 * x) * d ^ 2 -
      (6 * w ^ 2 + w ^ 3 / x) * a ^ 3 - 3 * (4 * w + w ^ 2 / x) * a * d ^ 2 =
    w * (a * c + a * magneticSq - 9 * a * d ^ 2 + d * f + k * a ^ 2 + k * d ^ 2 - 4 * a ^ 3 +
      x * (k * c - a * c - 5 * k * a ^ 2 + 5 * a ^ 3) -
      (a ^ 3 + 3 * a * d ^ 2) / x) := by
  dsimp
  field_simp
  ring

/-- Diagonal principal-frame third azimuthal moment, using the sixth
and mixed cosine moments 5/16 and 1/16. -/
theorem principal_cubic (p q : ℝ) :
    (5 * (p ^ 3 + q ^ 3) + 3 * (p ^ 2 * q + p * q ^ 2)) / 16 =
    (p + q) * (5 * (p + q) ^ 2 - 12 * p * q) / 16 := by ring

/-- The magnetic part of the inverse moment depends on field direction. -/
theorem principal_magnetic (p q l m : ℝ) :
    (3 * p * l ^ 2 + p * m ^ 2 + q * l ^ 2 + 3 * q * m ^ 2) / 8 =
    ((p + q) * (l ^ 2 + m ^ 2) + 2 * (p * l ^ 2 + q * m ^ 2)) / 8 := by ring

/-- Coefficient of the regular pressure-anisotropy moment from
the first three moments of the normal curvature. -/
theorem regular_coefficient (k G : ℝ) :
    let second := (3 * k ^ 2 - 4 * G) / 8
    let third := k * (5 * k ^ 2 - 12 * G) / 16
    k * (k ^ 2 / 2 - G) - (k * second - G * k / 2) - 5 * k * second + 5 * third =
      -k * (3 * k ^ 2 + 20 * G) / 16 := by
  dsimp
  ring

/-- At an elliptic support point use positive principal curvatures for
the outward normal. The regular coefficient costs at most four times the
geometric contribution to the inverse coefficient. -/
theorem elliptic_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let k := p + q
    let C := k * (5 * k ^ 2 - 12 * p * q) / 16
    0 < C ∧ k * (3 * k ^ 2 + 20 * p * q) / 16 ≤ 4 * C := by
  dsimp
  have hk : 0 < p + q := by linarith
  constructor
  · have h : 0 < 5 * (p + q) ^ 2 - 12 * p * q := by
      nlinarith [sq_nonneg (p - q), mul_pos hp hq]
    positivity
  · nlinarith only [mul_nonneg hk.le (sq_nonneg (p - q))]

/-- For a single change of sign in the angular derivative, the weight
1/x on a squared pitch x sees a larger contrast than the weight x. -/
theorem pitch_comparison {x t y : ℝ} (hx : 0 < x) (unit : x ≤ 1)
    (crossing : 0 ≤ (t - x) * y) :
    (t - x) * y ≤ t * (y / x) - y := by
  apply le_of_mul_le_mul_right _ hx
  have h := mul_le_mul_of_nonneg_right unit crossing
  field_simp
  nlinarith only [h]

/-- Integrate the comparison for any finite pitch law with the stated
zero moment. The singular integrand is zero on the plateau in the application. -/
theorem integrated_pitch {X : Type*} [MeasurableSpace X] (μ : Measure X) (x y : X → ℝ)
    {t : ℝ} (range : ∀ᵐ i ∂μ, 0 < x i ∧ x i ≤ 1)
    (sign : ∀ᵐ i ∂μ, 0 ≤ (t - x i) * y i)
    (hi : Integrable y μ) (hi₁ : Integrable (fun i => x i * y i) μ)
    (hi₂ : Integrable (fun i => y i / x i) μ) (centered : ∫ i, y i ∂μ = 0) :
    -(∫ i, x i * y i ∂μ) ≤ t * ∫ i, y i / x i ∂μ := by
  have cmp := integral_mono_ae ((hi.const_mul t).sub hi₁) ((hi₂.const_mul t).sub hi)
    (by
      filter_upwards [range, sign] with i hr hs
      simpa only [sub_mul, Pi.sub_apply] using pitch_comparison hr.1 hr.2 hs)
  simp only [Pi.sub_apply] at cmp
  rw [integral_sub (hi.const_mul t) hi₁, integral_sub (hi₂.const_mul t) hi,
    integral_const_mul, integral_const_mul, centered] at cmp
  simpa using cmp

/-- Every nonconstant, sufficiently narrow single-notch factor has strict
positive response with the inward normal convention. -/
theorem strict_response {inverse regular t A B : ℝ} (pitch : t < 1 / 4)
    (pt : 0 < t) (anisotropy : regular < 0) (balance : -regular ≤ t * inverse)
    (convex : 0 < A) (ratio : B ≤ 4 * A) :
    0 < A * inverse + B * regular := by
  have h : 0 < inverse := pos_of_mul_pos_right (by linarith : 0 < t * inverse) pt.le
  have d : 0 < inverse + 4 * regular := by nlinarith only [balance, mul_lt_mul_of_pos_right pitch h]
  nlinarith only [mul_pos convex d, mul_le_mul_of_nonpos_right ratio anisotropy.le]

/-- Combining nonnegative responses with one strict factor contradicts
the zero normal slope of the second pressure derivative. -/
theorem no_third_reflection {ι : Type*} [Fintype ι] (response : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ response i) (strict : ∃ i, 0 < response i)
    (slope : ℝ) (flat : slope = 0) (reflection : slope = -∑ i, response i) : False := by
  obtain ⟨i, hi⟩ := strict
  have h := Finset.single_le_sum (f := response) (fun j _ => nonnegative j) (Finset.mem_univ i)
  linarith

/-- Two adjustable notch coefficients can match both signed angular
functionals provided the two responses are independent. -/
theorem two_scale_match {a b c d m n : ℝ} (rank : a * d - b * c ≠ 0) :
    let u := (d * m - b * n) / (a * d - b * c)
    let v := (a * n - c * m) / (a * d - b * c)
    a * u + b * v = m ∧ c * u + d * v = n := by
  dsimp
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff rank] <;> ring

end PlasmaLean.Design.ThirdAngularObstruction
