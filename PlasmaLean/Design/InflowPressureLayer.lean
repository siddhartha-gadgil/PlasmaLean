/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InteriorPressureCrossing
import Mathlib.Tactic

/-! # Cold pressure inflow in a self-consistent charged layer -/

public section
namespace PlasmaLean.Design.InflowPressureLayer

open scoped Topology

/-- For three ordered incident energies, the null vector of the particle
flux and momentum still has nonzero reciprocal-energy moment. This gives
the signed odd packets their independent pressure flux. -/
theorem three_energies {a b c : ℝ} (positive : 0 < a) (ab : a < b) (bc : b < c) :
    (b - c) + (c - a) + (a - b) = 0 ∧
    a * (b - c) + b * (c - a) + c * (a - b) = 0 ∧
    (b - c) / a + (c - a) / b + (a - b) / c < 0 := by
  refine ⟨by ring, by ring, ?_⟩
  have pb := positive.trans ab
  have pc := pb.trans bc
  have det : (b - c) / a + (c - a) / b + (a - b) / c =
      ((a - b) * (a - c) * (b - c)) / (a * b * c) := by
    field_simp
    ring
  rw [det]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr ab)
      (sub_neg.mpr (ab.trans bc))) (sub_neg.mpr bc)) (by positivity)

/-- With number flux and mechanical momentum zero, kinetic energy carries
no signed flux. The reciprocal-energy moment still determines pressure flow. -/
theorem flux_identity {m c particle momentum inverseEnergy energyFlux pressureFlux : ℝ}
    (number : particle = 0) (rest : momentum = 0)
    (energy : energyFlux = c ^ 2 * momentum - m * c ^ 2 * particle)
    (pressure : 3 * pressureFlux = c ^ 2 * momentum - m ^ 2 * c ^ 4 * inverseEnergy) :
    energyFlux = 0 ∧ 3 * pressureFlux = -(m ^ 2 * c ^ 4) * inverseEnergy := by
  simp only [number, rest, mul_zero, sub_zero, zero_sub] at energy pressure
  constructor <;> linarith only [energy, pressure]

/-- The mass-squared counterflow allocates the desired total pressure flux
while canceling its magnetic contribution to the first current derivative. -/
theorem counterflow {electron ion F : ℝ} (pe : 0 < electron) (order : electron < ion) :
    let e := -electron ^ 2 * F / (ion ^ 2 - electron ^ 2)
    let d := ion ^ 2 * F / (ion ^ 2 - electron ^ 2)
    e + d = F ∧ e / electron ^ 2 + d / ion ^ 2 = 0 := by
  dsimp only
  have pi := pe.trans order
  have gap : ion ^ 2 - electron ^ 2 ≠ 0 := by
    have prod := mul_pos (sub_pos.mpr order) (add_pos pi pe)
    nlinarith
  constructor <;> field_simp <;> ring

/-- A transverse single-species pressure supply in the constant even
background has a nonzero current derivative and Maxwell field acceleration. -/
theorem single_species_field {factor transverse currentSlope ε electricSecond : ℝ}
    (charged : factor ≠ 0) (cross : transverse ≠ 0) (vacuum : ε ≠ 0)
    (kinetic : currentSlope = -factor * transverse)
    (maxwell : electricSecond = -currentSlope / ε) :
    currentSlope ≠ 0 ∧ electricSecond ≠ 0 := by
  have jp : currentSlope ≠ 0 := kinetic ▸ mul_ne_zero (neg_ne_zero.mpr charged) cross
  exact ⟨jp, maxwell ▸ div_ne_zero (neg_ne_zero.mpr jp) vacuum⟩

/-- The launch energy and the low-temperature common target imply a large
strict margin for the actual feedback denominator, in pascals. -/
theorem pressure_margin {energy target : ℝ} (low : 1.43e6 < energy)
    (high : energy < 1.443e6) (cap : energy ≤ 1.506 * target)
    (lower : 1.5 * target ≤ energy) :
    460000 < target - 480652.9902 ∧ target - 480652.9902 < 500000 := by
  constructor <;> linarith

/-- More than 99.9999 percent of actual local pressure increase is
supplied by transport, with a strictly positive low common rate. -/
theorem transport_fraction {slope inward ν D work : ℝ}
    (rising : 12000 < slope) (rate : ν ≤ 2e-8) (response : 0 ≤ D)
    (upper : D ≤ 500000) (electric : work ≤ 0.001)
    (budget : slope = inward + ν * D + work) : 0.999999 * slope < inward := by
  have term := mul_le_mul_of_nonneg_right rate response
  linarith only [term, upper, electric, budget, rising]

/-- In normal collar coordinates the real volume Jacobian must multiply
the signed pressure flux. The indicated primitive supplies constant
inward pressure per unit volume even on curved, unequal parallel areas. -/
theorem curved_divergence {J primitive : ℝ → ℝ} {a z : ℝ} (positive : 0 < J z)
    (nearby : ∀ᶠ u in 𝓝 z, J u ≠ 0)
    (area : HasDerivAt primitive (J z) z) :
    HasDerivAt (fun u => J u * (-(a * primitive u) / J u)) (-a * J z) z ∧
      (-a * J z) / J z = -a := by
  constructor
  · apply ((area.const_mul a).neg.congr_deriv (by ring)).congr_of_eventuallyEq
    filter_upwards [nearby] with u nonzero
    change J u * (-(a * primitive u) / J u) = -(a * primitive u)
    field_simp
  · exact mul_div_cancel_right₀ _ positive.ne'

/-- Reversing the tangential momentum keeps the normal-curvature term
and reverses the magnetic one. Both specular comparisons cannot vanish
when the radial-angular profile has nonzero pitch derivative. -/
theorem material_mismatch {pitch curvature magnetic : ℝ}
    (angular : pitch ≠ 0) (guide : magnetic ≠ 0) :
    ¬ (pitch * (curvature + magnetic) = 0 ∧
      pitch * (curvature - magnetic) = 0) := by
  rintro ⟨plus, minus⟩
  have p := (mul_eq_zero.mp plus).resolve_left angular
  have m := (mul_eq_zero.mp minus).resolve_left angular
  exact guide (by linarith)

/-- A corrected even normal derivative at a nongrazing material event
is fixed by the actual wall base's angular derivative and normal acceleration. -/
theorem required_material_slope {v normal pitch acceleration : ℝ} (transverse : v ≠ 0) :
    v * normal + pitch * acceleration = 0 ↔ normal = -(pitch * acceleration) / v := by
  rw [eq_div_iff transverse]
  constructor <;> intro h <;> linarith only [h]

/-- Smooth even angular data have the form Φ(μ)−Φ(0)=μ²g(μ). Integration
by parts converts their forced normal pressure slope to a sign test
against the grazing value, without a division at μ=0. -/
theorem centered_angular_moment {g g' : ℝ → ℝ}
    (deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (left : IntervalIntegrable (fun u => (1 - u ^ 2) * (2 * g u + u * g' u))
      MeasureTheory.volume (-1 : ℝ) 1)
    (right : IntervalIntegrable (fun u => (1 + u ^ 2) * g u) MeasureTheory.volume (-1 : ℝ) 1) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (2 * g u + u * g' u)) =
      ∫ u in (-1 : ℝ)..1, (1 + u ^ 2) * g u := by
  have d (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun x => x * (1 - x ^ 2) * g x)
        ((1 - u ^ 2) * (2 * g u + u * g' u) - (1 + u ^ 2) * g u) u := by
    have grad := ((hasDerivAt_id' u).fun_mul
      (((hasDerivAt_id' u).fun_pow 2).const_sub 1)).fun_mul (deriv u hu)
    convert grad using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d (left.sub right)
  rw [intervalIntegral.integral_sub left right] at h
  norm_num at h
  linarith

/-- Each factor of the reflected Gaussian Dirichlet kernel is positive
at interior points of the quadrant used to preserve angular monotonicity. -/
theorem reflected_gaussian_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    0 < Real.exp (-((x - y) ^ 2) / t) - Real.exp (-((x + y) ^ 2) / t) := by
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  apply (div_lt_div_iff_of_pos_right ht).mpr
  nlinarith only [mul_pos hx hy]

/-- A nonzero signed angular moment at a curved material point excludes
zero normal pressure gradient even when the gas-side radial slope is free. -/
theorem no_harmonic_balance {meanCurvature angular slope : ℝ}
    (curved : meanCurvature ≠ 0) (moment : angular ≠ 0)
    (material : slope = -(meanCurvature / 2) * angular) : slope ≠ 0 := by
  rw [material]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero curved (by norm_num))) moment

/-- The absent directions outside a centered high-pressure belt give a
large curvature coefficient with the actual N417 angular aperture. -/
theorem material_belt_coefficient {high response : ℝ} (pressure : 480500 ≤ high)
    (belt : ((1e-14 : ℝ)⁻¹ ^ 2 - 1) * high ≤ -response) :
    2.4e33 < -response / 2 := by
  norm_num at belt
  linarith

/-- The actual N417 interpolation retains a fixed positive fraction of its
centered launch spectrum even at the largest permitted value of h. -/
theorem retained_centered_pressure {h w : ℝ} (ceiling : h ≤ 955137)
    (weight : (956499.450498 - 480652.9902) * w = h - 480652.9902) :
    0.0028 < 1 - w := by linarith

end PlasmaLean.Design.InflowPressureLayer
