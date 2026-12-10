/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.AmpereCollarContinuation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A grazing population repairs the first pressure and current derivatives

The first angular functional can be cancelled with a positive off-equator bump.
The next pressure derivative in the actual curved vessel has a positive
coefficient from both the material shape and the magnetic guide.
-/

public section
noncomputable section

namespace PlasmaLean.Design.GrazingPressureCollar

open MeasureTheory Set

/-- Weight of the angular variation from its constant grazing value in the
first normal current and pressure derivatives. -/
def firstWeight (t : ℝ) : ℝ := (1 + t ^ 2) / t ^ 2

/-- Weight of the same variation in the second normal pressure derivative. -/
def secondWeight (t : ℝ) : ℝ := (3 - t ^ 2) / t ^ 4

/-- The ratio of second to first angular weights. -/
def ratio (t : ℝ) : ℝ := (3 - t ^ 2) / (t ^ 2 * (1 + t ^ 2))

/-- A positive outer bump cancels the material first jet without changing
the value at grazing. -/
theorem cancel_first {taper bump : ℝ} (falls : taper < 0) (rises : 0 < bump) :
    0 < -taper / bump ∧ taper + (-taper / bump) * bump = 0 := by
  constructor
  · exact div_pos (neg_pos.mpr falls) rises
  · field_simp
    ring

/-- Differentiating the elementary integration-by-parts multipliers yields
the first and second angular weights. -/
theorem angular_primitives {t : ℝ} (pos : 0 < t) :
    HasDerivAt (fun u : ℝ => u⁻¹ - u) (-firstWeight t) t ∧
    HasDerivAt (fun u : ℝ => (u⁻¹) ^ 3 - u⁻¹) (-secondWeight t) t := by
  have reciprocal := (hasDerivAt_id' t).inv pos.ne'
  constructor
  · apply (reciprocal.sub (hasDerivAt_id' t)).congr_deriv
    dsimp [firstWeight]
    field_simp
    ring
  · apply ((reciprocal.pow 3).sub reciprocal).congr_deriv
    dsimp [secondWeight]
    field_simp
    ring

/-- Integration by parts on an angular interval away from zero. The
subtracted trace starts at zero, and both physical primitives vanish at
the upper endpoint. A constant grazing plateau then permits extending the
result across the skipped neighborhood of zero. -/
theorem angular_moment_identity {a b : ℝ} {D D' primitive weight : ℝ → ℝ}
    (left : D a = 0) (right : primitive b = 0)
    (traceDeriv : ∀ t ∈ uIcc a b, HasDerivAt D (D' t) t)
    (weightDeriv : ∀ t ∈ uIcc a b, HasDerivAt primitive (-weight t) t)
    (slope : IntervalIntegrable (fun t => primitive t * D' t) volume a b)
    (moment : IntervalIntegrable (fun t => weight t * D t) volume a b) :
    (∫ t in a..b, primitive t * D' t) = ∫ t in a..b, weight t * D t := by
  have derivative (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => primitive s * D s) (primitive t * D' t - weight t * D t) t := by
    apply ((weightDeriv t ht).mul (traceDeriv t ht)).congr_deriv
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative (slope.sub moment)
  rw [intervalIntegral.integral_sub slope moment, right, left, zero_mul, mul_zero, sub_zero,
    sub_eq_zero] at h
  exact h

/-- The angular weights form a strictly ordered pair on positive pitches. -/
theorem ratio_strict {u v : ℝ} (hu : 0 < u) (lt : u < v) (upper : v ≤ 1) :
    ratio v < ratio u := by
  have hv := hu.trans lt
  have squares := (sq_lt_sq₀ hu.le hv.le).mpr lt
  have numerator : 0 < 3 - v ^ 2 := by nlinarith
  have denom : u ^ 2 * (1 + u ^ 2) < v ^ 2 * (1 + v ^ 2) := by
    gcongr
  unfold ratio
  calc
    _ < (3 - v ^ 2) / (u ^ 2 * (1 + u ^ 2)) :=
      div_lt_div_of_pos_left numerator (by positivity) denom
    _ < _ := div_lt_div_of_pos_right (by linarith) (by positivity)

/-- The fixed-sign separation of the two parts of the wall aperture is
detected by the actual integrals. No lower bound on the bump height is used. -/
theorem separated_moments {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (first second : X → ℝ) (cut : ℝ) (h₁ : Integrable first ν) (h₂ : Integrable second ν)
    (cancel : (∫ x, first x ∂ν) = 0)
    (separated : ∀ᵐ x ∂ν, 0 ≤ second x - cut * first x)
    (strict : 0 < ν (Function.support (fun x => second x - cut * first x))) :
    0 < ∫ x, second x ∂ν := by
  have h := (integral_pos_iff_support_of_nonneg_ae separated
    (h₂.sub (h₁.const_mul cut))).mpr strict
  rwa [integral_sub h₂ (h₁.const_mul cut), integral_const_mul, cancel, mul_zero, sub_zero] at h

/-- A second, near-grazing deficit and an accompanying positive reinforcing
bump can cancel both tested linear functionals exactly. -/
theorem cancel_second {S P Q R T : ℝ} (bump : 0 < P) (baseline : 0 < S)
    (leverage : 0 < T - Q * R / P) :
    let a := S / (T - Q * R / P)
    let b := a * Q / P
    0 < a ∧ -a * Q + b * P = 0 ∧ S - a * T + b * R = 0 := by
  dsimp only
  refine ⟨div_pos baseline leverage, ?_, ?_⟩
  · field_simp; ring
  · have eq := div_mul_cancel₀ S leverage.ne'
    calc
      _ = S - S / (T - Q * R / P) * (T - Q * R / P) := by ring
      _ = 0 := by rw [eq, sub_self]

/-- After azimuthal averaging, the squared normal curvature has this
coefficient, by the second and fourth circular moments of a unit tangent. -/
theorem curvature_average (k₁ k₂ : ℝ) :
    3 / 8 * k₁ ^ 2 + 2 / 8 * k₁ * k₂ + 3 / 8 * k₂ ^ 2 =
      ((k₁ + k₂) ^ 2 + 2 * (k₁ ^ 2 + k₂ ^ 2)) / 8 := by ring

/-- The two successive noncharacteristic transport equations give the
physical normal Hessian of the angular law. The factor two accounts for
the normal derivative of its first off-wall extension. -/
theorem normal_transport_jet {t g slope turn Vturn normalTurn firstNormal second : ℝ}
    (transverse : t ≠ 0) (first : firstNormal = -g * normalTurn)
    (transport : t * second = slope * turn ^ 2 + g * Vturn) :
    2 * firstNormal + second =
      (slope / t) * turn ^ 2 + (g / t) * Vturn - 2 * g * normalTurn := by
  rw [first]
  field_simp
  linear_combination transport

/-- Integration by parts of the two derivative terms in the normal Hessian.
The first angular constraint is the equality z₀ = z₂. -/
theorem normal_hessian_reduction (K ksq magnetic zneg z₀ z₂ : ℝ) (first : z₀ = z₂) :
    K * (zneg + 2 * z₀ - 3 * z₂) - ksq / 2 * (z₀ - z₂) +
      magnetic * ((zneg + z₀) / 2 - z₀) =
      (K + magnetic / 2) * (zneg - z₀) := by rw [first]; ring

/-- The coefficient of the second angular moment is positive even if the
principal curvatures have opposite signs. -/
theorem curved_magnetic_hessian {k₁ k₂ rigidity moment : ℝ}
    (field : rigidity ≠ 0) (positive : 0 < moment) :
    0 < (((k₁ + k₂) ^ 2 + 2 * (k₁ ^ 2 + k₂ ^ 2)) / 8 + rigidity ^ 2 / 2) * moment := by
  apply mul_pos _ positive
  have := sq_pos_of_ne_zero field
  nlinarith only [this, sq_nonneg (k₁ + k₂), sq_nonneg k₁, sq_nonneg k₂]

/-- Explicit normalized lower bound from support below δ/2 for the positive
part, and above 3δ/4 for the negative part after subtraction. -/
theorem aperture_hessian_floor {δ lost separation aperture moment : ℝ}
    (scale : 0 < δ) (number : 0 < aperture)
    (low : 3 / (4 * δ) ≤ lost) (gap : 17 / (3 * δ ^ 2) ≤ separation)
    (area : aperture ≤ 4 * δ / 3) (pair : lost * separation ≤ moment) :
    3 / δ ^ 4 < moment / aperture := by
  have hl : 0 ≤ lost := le_trans (by positivity) low
  have both := mul_le_mul low gap (by positivity) hl
  apply (lt_div_iff₀ number).mpr
  calc
    _ ≤ 3 / δ ^ 4 * (4 * δ / 3) :=
      mul_le_mul_of_nonneg_left area (by positivity)
    _ < 3 / (4 * δ) * (17 / (3 * δ ^ 2)) := by
      have h := div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 17 / 4)
        (pow_pos scale 3)
      convert h using 1 <;> field_simp
    _ ≤ _ := both.trans pair

/-- A triangular expansion at imaginary infinity with nonzero diagonal
recovers all radial moments, one degree at a time. -/
theorem all_disk_moments {moment diagonal lower : ℕ → ℝ}
    (diag : ∀ n, diagonal n ≠ 0)
    (triangular : ∀ n, (∀ j < n, moment j = 0) → lower n = 0)
    (vanishes : ∀ n, diagonal n * moment n + lower n = 0) : ∀ n, moment n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have eq := vanishes n
    rw [triangular n ih, add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (diag n)

/-- Taylor coefficients of the square-root kernel that supplies the
highest radial moment at each order in the disk integral. -/
def sqrtCoefficient : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((1 / 2 : ℝ) - n) / (n + 1) * sqrtCoefficient n

/-- Every leading radial coefficient is present in the expansion at
imaginary infinity. -/
theorem sqrt_coefficient_nonzero (n : ℕ) : sqrtCoefficient n ≠ 0 := by
  induction n with
  | zero => norm_num [sqrtCoefficient]
  | succ n ih =>
    have nr : (1 / 2 : ℝ) - n ≠ 0 := by
      rcases n with _ | n
      · norm_num
      · push_cast
        have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
    exact mul_ne_zero (div_ne_zero nr (by positivity)) ih

end PlasmaLean.Design.GrazingPressureCollar
