/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.KineticWallImpulse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Angular concentration forced by low wall incidence

The probability law weights particles by their contribution to the kinetic
stress trace. All aperture and entropy tests may use wall or wall-time
averaging. A thermal subset can use only the available normal stress and power.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AngularWallBudget
open MeasureTheory Set

/-- The moment identity normalizes by three times the scalar pressure. -/
theorem normalized_moment {p normal moment : ℝ} (hp : 0 < p)
    (ratio : normal < 0.000323 * p) (trace : 3 * p * moment = normal) :
    moment < 0.000323 / 3 := by
  by_contra! h
  have b := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * p by linarith)
  linarith

/-- A trace-weighted probability law with small squared normal cosine
concentrates in the tangent belt. This formulation allows any aperture. -/
theorem aperture {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (cosine : X → ℝ) (A : Set X) (hm : MeasurableSet A) (b : ℝ)
    (hi : Integrable (fun x => (cosine x) ^ 2) μ)
    (outside : ∀ x ∉ A, b ^ 2 ≤ (cosine x) ^ 2) :
    b ^ 2 * (1 - μ.real A) ≤ ∫ x, (cosine x) ^ 2 ∂μ := by
  have lower := (integrable_const (b ^ 2) : Integrable _ μ).indicator hm.compl
  have point (x : X) : Aᶜ.indicator (fun _ => b ^ 2) x ≤ (cosine x) ^ 2 := by
    by_cases hx : x ∈ A
    · simpa [hx] using sq_nonneg (cosine x)
    · simpa [hx] using outside x hx
  have h := integral_mono lower hi point
  rw [integral_indicator_const _ hm.compl, measureReal_compl hm, smul_eq_mul] at h
  simpa [mul_comm, Measure.real] using h

/-- A 1/16 half-aperture already certifies a large variation distance
by testing a single measurable set. -/
theorem sixteenth_belt {mass moment δ : ℝ} (h : (1 / 16 : ℝ) ^ 2 * (1 - mass) ≤ moment)
    (cap : moment < 0.000323 / 3) (variation : mass - 1 / 16 ≤ δ) :
    0.97243 < mass ∧ 0.90993 < δ := by constructor <;> linarith

/-- Integrating the optimal common equatorial belt gives the sharp
cubic dependence on its mass. -/
theorem belt_cost (a : ℝ) :
    (∫ u in (0 : ℝ)..a, 2 * u * (a - u)) = a ^ 3 / 3 := by
  simp_rw [show ∀ u : ℝ, 2 * u * (a - u) = (2 * a) * u - 2 * u ^ 2 by intro u; ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- The reference isotropic survival function is 1-u. Total variation
controls each survival deficit and hence the entire integrated moment. -/
theorem sharp_variation_cost (tail : ℝ → ℝ) (δ m : ℝ) (hδ : δ ≤ 1)
    (hi : IntervalIntegrable (fun u => 2 * u * tail u) volume 0 (1 - δ))
    (event : ∀ u ∈ Icc 0 (1 - δ), 1 - u - δ ≤ tail u)
    (layer : (∫ u in (0 : ℝ)..(1 - δ), 2 * u * tail u) ≤ m) :
    (1 - δ) ^ 3 / 3 ≤ m := by
  rw [← belt_cost]
  apply le_trans _ layer
  apply intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hu.1] : 0 ≤ 2 * u)
  linarith only [event u hu]

/-- Numerical sharp variation floor for the operating normal-stress cap. -/
theorem variation_floor {δ m : ℝ} (cost : (1 - δ) ^ 3 / 3 ≤ m)
    (cap : m < 0.000323 / 3) : 0.93138 < δ := by
  by_contra! h
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 0.93138)
    (show 1 - 0.93138 ≤ 1 - δ by linarith) 3
  linarith

/-- The speed-dependent support estimate follows pointwise from weighted
AM-GM, with A = speed times aperture divided by trial speed, B its
inverse squared speed ratio, and t the aperture to power 2/3. -/
theorem fractional_support {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (product : t ^ 3 = A ^ 2 * B) : 3 * t ≤ 2 * A + B := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by linarith)
  have h := mul_nonneg (sq_nonneg (A - B)) (show 0 ≤ 8 * A + B by linarith)
  nlinarith only [product, h]

/-- A single trial speed of 17.4 m/s controls the angular moment of order
2/3 from the averaged one-way power and mass-shell inertia. -/
theorem fractional_moment_trial {p Q M moment : ℝ} (floor : 429000 ≤ p) (cap : Q ≤ 600)
    (inertia : M ≤ 0.197 + 6.07e-7 * p)
    (support : 9 * 17.4 * p * moment ≤ 8 * Q + 17.4 ^ 3 * M) :
    moment < 0.00010732 := by
  by_contra! h
  have prod := mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith)
  linarith

/-- Fractions from the direct fractional-moment bound. The first
moment inequality uses the isotropic tail integrated to the 2/3 power. -/
theorem fractional_floors {δ tail moment : ℝ} (hm : 0 ≤ moment)
    (variation : (1 - δ) ^ 5 ≤ (5 * moment / 3) ^ 3)
    (apertureBound : tail ≤ 6.35 * moment) (cap : moment < 0.00010732) :
    0.99435 < δ ∧ 0.999318 < 1 - tail := by
  constructor
  · by_contra! low
    have pl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 0.99435)
      (show 1 - 0.99435 ≤ 1 - δ by linarith) 5
    have pu := pow_le_pow_left₀ (show 0 ≤ 5 * moment / 3 by linarith)
      (show 5 * moment / 3 ≤ 5 * 0.00010732 / 3 by linarith) 3
    linarith
  · linarith

/-- Energy-resolved isotropy separates speed and normal cosine. The
21.9 m/s scalar trial then directly bounds all such thermal pressure. -/
theorem isotropic_thermal_budget {p Q M pIso : ℝ} (floor : 429000 ≤ p) (cap : Q ≤ 600)
    (inertia : M ≤ 0.197 + 6.07e-7 * p)
    (support : 9 * 21.9 * pIso ≤ 16 * Q + 21.9 ^ 3 * M) :
    pIso < 0.00017036 * p := by linarith

/-- Angular isotropy alone costs 3/5 of a fractional moment per unit
of trace weight, even if energy and direction are correlated. -/
theorem isotropic_marginal_budget {w moment : ℝ} (isotropic : 3 / 5 * w ≤ moment)
    (cap : moment < 0.00010732) : w < 0.00017887 := by linarith

/-- The positive integrand of the relative-entropy gap between a wall
angular density and the quadratic exponential tilt (at x=0 by continuity). -/
theorem gibbs_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using hy.le
  have bound := Real.one_sub_inv_le_log_of_pos (div_pos h hy)
  have hh := mul_le_mul_of_nonneg_left bound h.le
  rw [inv_div] at hh
  field_simp [h.ne'] at hh
  linarith

/-- Gibbs' inequality integrated against the joint isotropic reference.
The partition identity here is precisely expansion of the logarithm
and equality of the probability masses. -/
theorem entropy_tilt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r tilt : X → ℝ) (hr : ∀ x, 0 ≤ r x) (ht : ∀ x, 0 < tilt x)
    (entropy tiltRate moment logZ : ℝ) (partition :
    entropy + tiltRate * moment + logZ =
      ∫ x, r x * Real.log (r x / tilt x) - r x + tilt x ∂μ) :
    -tiltRate * moment - logZ ≤ entropy := by
  have pos : 0 ≤ ∫ x, r x * Real.log (r x / tilt x) - r x + tilt x ∂μ :=
    integral_nonneg (fun x => gibbs_gap (hr x) (ht x))
  linarith

/-- Every positive pressure component whose normal stress fraction has
a lower bound must fit within the total wall budget. -/
theorem component_budget {p normal component fraction : ℝ}
    (cap : normal < 0.000323 * p) (lower : fraction * component ≤ normal) :
    fraction * component < 0.000323 * p := lower.trans_lt cap

/-- Thermal incidence uses each species' own pressure and thermal speed.
The rest of the wall distribution can have an arbitrary spectrum. -/
theorem thermal_flux_density {n T energy speed Q : ℝ} (positive : 0 < energy * T * speed)
    (flux : n * energy * T * speed ≤ Q) (cap : Q ≤ 600) :
    n ≤ 600 / (energy * T * speed) := by
  apply (le_div_iff₀ positive).mpr
  linarith

/-- A cohort undergoing angular heat flow contributes its degree-two
relaxation even when its initial momentum is perfectly tangent. -/
theorem diffusion_fraction {w decay start final other budget : ℝ}
    (mass : 0 ≤ w) (nonneg : 0 ≤ start) (heat : 0 ≤ decay)
    (law : final = 1 + (start - 1) * decay) (rest : 0 ≤ other)
    (reading : w * final + other ≤ budget) : w * (1 - decay) ≤ budget := by
  have h := mul_nonneg mass (mul_nonneg nonneg heat)
  rw [law] at reading
  nlinarith only [h, reading, rest]

/-- A numerical exposure test with the normalization ∂ₜ f = D Δ f. -/
theorem exposure_ceiling {a : ℝ}
    (budget : 1 - Real.exp (-6 * a) ≤ 0.000323) : a < 0.000054 := by
  have e := Real.add_one_le_exp (6 * a)
  have hpos := Real.exp_pos (6 * a)
  rw [show -6 * a = -(6 * a) by ring, Real.exp_neg] at budget
  have h : 0.999677 ≤ 1 / Real.exp (6 * a) := by rw [one_div]; linarith
  have hmul := (le_div_iff₀ hpos).mp h
  linarith

/-- For a heat kernel started at a single direction, three times the
squared second moment is a supersolution of the fourth-moment ODE. -/
theorem heat_kurtosis_comparison (m : ℝ) :
    0 ≤ 6 * m * (2 - 6 * m) + 20 * (3 * m ^ 2) - 12 * m := by
  nlinarith only [sq_nonneg m]

/-- Moment interpolation and the heat-kernel kurtosis bound give
fractional angular spreading, uniformly over deterministic start angles. -/
theorem heat_fractional_cost {second fourth fractional decay : ℝ} (hs : 0 ≤ second)
    (hf : 0 ≤ fourth) (hj : 0 ≤ fractional) (floor : 1 - decay ≤ 3 * second)
    (kurt : fourth ≤ 3 * second ^ 2) (holder : second ^ 5 ≤ fractional ^ 3 * fourth ^ 2) :
    1 - decay ≤ 27 * fractional ^ 3 := by
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz] at floor
    nlinarith only [floor, pow_nonneg hj 3]
  have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf kurt 2) (pow_nonneg hj 3)
  have scale : second ^ 4 * second ≤ second ^ 4 * (9 * fractional ^ 3) := by
    nlinarith only [holder, bound]
  have cmp := (mul_le_mul_iff_right₀ (pow_pos hp 4)).mp scale
  linarith

/-- Finite exposure of a whole pressure cohort after applying the
uniform fractional-moment lower bound at every starting direction. -/
theorem fractional_exposure_ceiling {a : ℝ}
    (budget : 1 - Real.exp (-6 * a) ≤ 27 * (0.00010732 : ℝ) ^ 3) : a < 5.57e-12 := by
  have e := Real.add_one_le_exp (6 * a)
  rw [show -6 * a = -(6 * a) by ring, Real.exp_neg] at budget
  have h : 1 - 27 * (0.00010732 : ℝ) ^ 3 ≤ 1 / Real.exp (6 * a) := by
    rw [one_div]
    linarith
  have hmul := (le_div_iff₀ (Real.exp_pos (6 * a))).mp h
  linarith

end PlasmaLean.Design.AngularWallBudget
