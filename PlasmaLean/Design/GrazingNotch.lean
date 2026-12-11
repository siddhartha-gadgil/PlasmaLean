/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InflowPressureLayer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Curvature-neutral angular data at specular material -/

public section
namespace PlasmaLean.Design.GrazingNotch

open MeasureTheory Real

/-- The unique cut amplitude removes the signed curvature moment. The
retained angular mass is strictly positive and can be normalized back. -/
theorem notch_parameters {moment cutMoment mass cutMass : ℝ}
    (cut : cutMoment < moment) (centered : moment < 0)
    (full : 0 < mass) (part : cutMass ≤ mass) :
    let amplitude := moment / cutMoment
    let retained := mass - amplitude * cutMass
    0 < amplitude ∧ amplitude < 1 ∧ 0 < retained ∧ mass / retained * retained = mass ∧
      (∀ t : ℝ, moment - t * cutMoment = 0 ↔ t = amplitude) := by
  dsimp only
  have hc := cut.trans centered
  have hl := div_pos_of_neg_of_neg centered hc
  have hu : moment / cutMoment < 1 := (div_lt_iff_of_neg hc).mpr (by simpa using cut)
  have retained : 0 < mass - moment / cutMoment * cutMass := by
    have bound := mul_le_mul_of_nonneg_left part hl.le
    have strict := mul_lt_mul_of_pos_right hu full
    linarith
  refine ⟨hl, hu, retained, div_mul_cancel₀ _ retained.ne', fun t => ?_⟩
  rw [eq_div_iff hc.ne]
  constructor <;> intro h <;> linarith

/-- For any measured angular integral, the normalized corrected law has
this exact integral. Apply to the density and the curvature integrands. -/
theorem corrected_integral {A G : ℝ → ℝ} {s t : ℝ}
    (hA : IntervalIntegrable A volume (-1) 1) (hG : IntervalIntegrable G volume (-1) 1) :
    (∫ u in (-1 : ℝ)..1, s * (A u - t * G u)) =
      s * ((∫ u in (-1 : ℝ)..1, A u) - t * ∫ u in (-1 : ℝ)..1, G u) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hA (hG.const_mul t),
    intervalIntegral.integral_const_mul]

/-- A cut moment of order inverse width needs an amplitude of order width. -/
theorem notch_amplitude_bound {j k c σ : ℝ} (width : 0 < σ) (scale : 0 < c)
    (negative : j < 0) (estimate : k * σ ≤ -c) :
    0 < j / k ∧ j / k ≤ (-j / c) * σ := by
  have hk : k < 0 := by by_contra! h; linarith [mul_nonneg h width.le]
  refine ⟨div_pos_of_neg_of_neg negative hk, (div_le_iff_of_neg hk).mpr ?_⟩
  have scaled := mul_le_mul_of_nonneg_left estimate (neg_nonneg.mpr negative.le)
  field_simp [scale.ne']
  linarith only [scaled]

/-- The cut preserves a strict positive angular floor and controls the
occupation ceiling before multiplication by the normalization constant. -/
theorem notch_pointwise {a g t : ℝ} (pos : 0 < a) (hg : 0 ≤ g) (unit : g ≤ 1)
    (ht : 0 ≤ t) (small : t < 1) :
    0 < (1 - t * g) * a ∧ (1 - t * g) * a ≤ a := by
  have up := mul_le_mul_of_nonneg_left unit ht
  have lo := mul_nonneg ht hg
  exact ⟨mul_pos (by linarith) pos, by nlinarith [mul_nonneg lo pos.le]⟩

/-- The divided derivative of the Gaussian-cut profile, expressed without
division at grazing when the original derivative factors through pitch. -/
theorem gaussian_product_derivative {A : ℝ → ℝ} {u d σ : ℝ}
    (original : HasDerivAt A (u * d) u) :
    HasDerivAt (fun x => Real.exp (-(x ^ 2) / σ ^ 2) * A x)
      (u * (Real.exp (-(u ^ 2) / σ ^ 2) * (d - 2 * A u / σ ^ 2))) u := by
  have dg := (((hasDerivAt_id' u).fun_pow 2).neg.div_const (σ ^ 2)).exp
  convert dg.mul original using 1
  simp
  ring

/-- Integrating a transverse quadratic form and a tangential magnetic
linear form on the actual azimuth leaves precisely the trace term. -/
theorem azimuth_trace (a b d e : ℝ) :
    (∫ x in 0..2 * π, a * cos x ^ 2 + b * sin x ^ 2 + d * cos x + e * sin x) =
      π * (a + b) := by
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_cos,
    integral_sin, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

/-- In principal coordinates the normal slope integrated over the full
sphere is minus π times mean-curvature trace times the pitch moment. -/
theorem spherical_slope (D : ℝ → ℝ) (k₁ k₂ m₁ m₂ : ℝ) :
    (∫ u in (-1 : ℝ)..1, -D u * ∫ x in 0..2 * π,
      (1 - u ^ 2) * k₁ * cos x ^ 2 + (1 - u ^ 2) * k₂ * sin x ^ 2 +
      √(1 - u ^ 2) * m₁ * cos x + √(1 - u ^ 2) * m₂ * sin x) =
      -(π * (k₁ + k₂)) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * D u := by
  simp_rw [azimuth_trace]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  ring

/-- The nongrazing cancellation extends to grazing if the derivative is
pitch times its smooth even divided derivative. -/
theorem reflection_jet (v μ d curvature magnetic : ℝ) :
    v * μ * (-d * (curvature + magnetic)) + v * (μ * d) * (curvature + magnetic) = 0 := by
  ring

/-- Antipodal tangential directions cancel the curvature part of a first
vector moment and retain just the magnetic bilinear form. -/
theorem paired_tangent (v d curvature magnetic : ℝ) :
    (v * (-d * (curvature + magnetic)) + (-v) * (-d * (curvature - magnetic))) / 2 =
      -d * v * magnetic := by ring

/-- The time derivative of ordinary dipole inflow has angular factor μ².
Its curvature moment is four times its angular mass. -/
theorem ordinary_dipole :
    (∫ u in (-1 : ℝ)..1, (1-u^2)*2) = 8/3 ∧
      (∫ u in (-1 : ℝ)..1, u^2) = 2/3 := by
  have d (u : ℝ) : HasDerivAt (fun v : ℝ => 2*v-2*v^3/3) ((1-u^2)*2) u := by
    convert (((hasDerivAt_id' u).const_mul 2).sub
      ((((hasDerivAt_id' u).fun_pow 3).const_mul 2).div_const 3)) using 1
    ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · norm_num [integral_pow]

/-- The cubic odd inflow has angular factor 5μ⁴−2μ² after taking its
normal velocity moment. It preserves the ordinary dipole flux and has
vanishing curvature moment in the time derivative of the wall trace. -/
theorem corrected_dipole :
    (∫ u in (-1 : ℝ)..1, (1-u^2)*(20*u^2-4)) = 0 ∧
      (∫ u in (-1 : ℝ)..1, 5*u^4-2*u^2) = 2/3 := by
  have d (u : ℝ) : HasDerivAt (fun v : ℝ => -4*v^5+8*v^3-4*v) ((1-u^2)*(20*u^2-4)) u := by
    convert (((((hasDerivAt_id' u).fun_pow 5).const_mul (-4)).add
      (((hasDerivAt_id' u).fun_pow 3).const_mul 8)).sub
      ((hasDerivAt_id' u).const_mul 4)) using 1
    ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]

/-- A smooth pulse with spatially constant pressure slope at ignition
cannot have the second specular curvature moment of a rising ordinary
dipole on a curved patch. -/
theorem ordinary_dipole_obstruction {curvature inlet slope : ℝ} (bend : curvature ≠ 0)
    (rising : 0 < inlet) (compatibility : slope = -(curvature / 2) * (4 * inlet)) :
    slope ≠ 0 := by
  rw [compatibility]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero bend (by norm_num))) (by positivity)

/-- A production term μ²G supported with one sign cannot supply rising
pressure and satisfy the differentiated curvature test. The right integral
is the integration-by-parts representation of its angular curvature moment. -/
theorem one_signed_production (G : ℝ → ℝ) (regular : Continuous G)
    (positive : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ G u) :
    2 * (∫ u in (-1 : ℝ)..1, u^2 * G u) ≤ ∫ u in (-1 : ℝ)..1, (1+u^2) * G u := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro u hu
  have prod := mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1+u by linarith [hu.1])
  nlinarith only [mul_nonneg (show 0 ≤ 1-u^2 by nlinarith only [prod]) (positive u hu)]

/-- At grazing in an isotropic radial band the kinetic slope and the
second specular slope of the time derivative agree only if the first
pitch derivative of the odd inlet vanishes or the normal acceleration does. -/
theorem grazing_second_reflection {speed oddSlope acceleration gasSlope : ℝ}
    (moving : speed ≠ 0) (kernel : gasSlope = -speed * oddSlope * acceleration)
    (specular : gasSlope = 2 * speed * oddSlope * acceleration) :
    oddSlope = 0 ∨ acceleration = 0 := by
  have h : speed * (oddSlope * acceleration) = 0 := by
    linarith only [kernel, specular]
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left moving)

/-- Two normalized angular bands away from grazing have different
inverse-pitch averages. Their signed weights carry the ordinary flux,
cancel the curvature moment exactly and vanish in a common grazing band. -/
theorem two_band_weights {near far : ℝ} (separation : far < near) (positive : 0 < far) :
    let low := -(2 / 3 : ℝ) * far / (near - far)
    let high := (2 / 3 : ℝ) * near / (near - far)
    low < 0 ∧ 0 < high ∧ low + high = 2 / 3 ∧ low * near + high * far = 0 := by
  dsimp only
  have gap := sub_pos.mpr separation
  have pos := positive.trans separation
  refine ⟨div_neg_of_neg_of_pos (by nlinarith) gap, by positivity, ?_, ?_⟩
  · field_simp [gap.ne']
    ring
  · field_simp [gap.ne']
    ring

/-- The odd second normal derivative changes the time derivative's
even normal slope by the desired residual without changing radial flux
if that residual has zero angular integral, including at grazing. -/
theorem second_normal_correction {X : Type*} [MeasurableSpace X] (m : Measure X)
    (v residual : X → ℝ) (flat : ∀ x, v x = 0 → residual x = 0)
    (balance : ∫ x, residual x ∂m = 0) :
    (∀ x, residual x - v x * (residual x / v x) = 0) ∧
      (∫ x, v x * (residual x / v x) ∂m) = 0 := by
  have h (x : X) : v x * (residual x / v x) = residual x := by
    by_cases zero : v x = 0
    · simp [zero, flat x zero]
    · field_simp [zero]
  constructor
  · simp [h]
  · simpa only [h] using balance

end PlasmaLean.Design.GrazingNotch
