/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Coulomb entropy production required by interspecies current

A tangential test of the Coulomb collision tensor measures the relative
mean velocity of two species. The classical weight is the fifth relative
speed moment. The relativistic weight uses the actual velocity and momentum
per mass separately. The weak integration-by-parts identity is a physical
input to the measure inequality.
-/

public section
namespace PlasmaLean.Kinetic.CollisionalCurrentEntropy

open MeasureTheory

/-- For a test along the first coordinate, the three terms in the
divergence of (|g|² Id - g⊗g)e₁ add to -2g₁. The other axes follow by
permuting the spatial coordinates. -/
theorem coulomb_test_divergence (a b c : ℝ) :
    deriv (fun _ : ℝ => b ^ 2 + c ^ 2) a +
        deriv (fun y : ℝ => -(a * y)) b + deriv (fun z : ℝ => -(a * z)) c = -2 * a := by
  have db : HasDerivAt (fun y : ℝ => -(a * y)) (-a) b := by
    simpa only [neg_mul, mul_one, id_eq] using (hasDerivAt_id b).const_mul (-a)
  have dc : HasDerivAt (fun z : ℝ => -(a * z)) (-a) c := by
    simpa only [neg_mul, mul_one, id_eq] using (hasDerivAt_id c).const_mul (-a)
  rw [deriv_const, db.deriv, dc.deriv]
  ring

/-- The pairwise Coulomb entropy integrand and the relative fifth moment
control the tested integral. The latter is the signed projection of the
IBP observable on the direction of the difference of mean velocities. -/
theorem pair_moment_bound {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (test diss fifth : X → ℝ) (ht : Integrable test ν) (hd : Integrable diss ν)
    (hf : Integrable fifth ν) (hp : 0 < ∫ x, fifth x ∂ν)
    (hi : 0 ≤ ∫ x, test x ∂ν)
    (hpoint : ∀ᵐ x ∂ν, 0 ≤ diss x ∧ 0 ≤ fifth x ∧
      test x ≤ Real.sqrt (diss x) * Real.sqrt (fifth x)) :
    (∫ x, test x ∂ν) ^ 2 ≤ (∫ x, diss x ∂ν) * (∫ x, fifth x ∂ν) := by
  let k := (∫ x, test x ∂ν) / (∫ x, fifth x ∂ν)
  have hk : 0 ≤ k := div_nonneg hi hp.le
  have young : ∀ᵐ x ∂ν, (2 * k) * test x ≤ diss x + k ^ 2 * fifth x := by
    filter_upwards [hpoint] with x h
    have p := mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ 2 * k by positivity)
    nlinarith only [p, sq_nonneg (Real.sqrt (diss x) - k * Real.sqrt (fifth x)),
      Real.sq_sqrt h.1, congrArg (fun z => k ^ 2 * z) (Real.sq_sqrt h.2.1)]
  have h := integral_mono_ae (ht.const_mul (2 * k)) (hd.add (hf.const_mul (k ^ 2))) young
  simp only [Pi.add_apply] at h
  rw [integral_add hd (hf.const_mul (k ^ 2)), integral_const_mul, integral_const_mul] at h
  dsimp only [k] at h
  field_simp [hp.ne'] at h
  nlinarith only [h]

/-- A unit poloidal cohomology test measures the signed current through a
longitudinal ribbon. With that geometric representation as input, this
weighted bound applies to the actual resistivity, current and metric-dual
test field. The left side is insensitive to the orientation of the cut. -/
theorem ohmic_ribbon_bound {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (vol : Measure X)
    (J h : X → F) (ρ : X → ℝ) {I : ℝ}
    (hρ : ∀ᵐ x ∂vol, 0 < ρ x)
    (hI : I = ∫ x, inner ℝ (J x) (h x) ∂vol)
    (hpair : Integrable (fun x => inner ℝ (J x) (h x)) vol)
    (hP : Integrable (fun x => ρ x * ‖J x‖ ^ 2) vol)
    (hG : Integrable (fun x => ‖h x‖ ^ 2 / ρ x) vol)
    (hpos : 0 < ∫ x, ‖h x‖ ^ 2 / ρ x ∂vol) :
    I ^ 2 ≤ (∫ x, ρ x * ‖J x‖ ^ 2 ∂vol) * (∫ x, ‖h x‖ ^ 2 / ρ x ∂vol) := by
  have hnon : 0 ≤ ∫ x, |inner ℝ (J x) (h x)| ∂vol := integral_nonneg fun _ => abs_nonneg _
  have hdual := pair_moment_bound vol (fun x => |inner ℝ (J x) (h x)|)
    (fun x => ρ x * ‖J x‖ ^ 2) (fun x => ‖h x‖ ^ 2 / ρ x)
    hpair.abs hP hG hpos hnon (by
      filter_upwards [hρ] with x hx
      have hp : 0 ≤ ρ x * ‖J x‖ ^ 2 := by positivity
      have hg : 0 ≤ ‖h x‖ ^ 2 / ρ x := by positivity
      refine ⟨hp, hg, (abs_real_inner_le_norm _ _).trans ?_⟩
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hg]
      apply le_of_eq
      field_simp)
  rw [hI, ← sq_abs]
  exact ((sq_le_sq₀ (abs_nonneg _) hnon).mpr abs_integral_le_integral_abs).trans hdual

/-- A sustained lower bound on the magnitude of a measured ribbon current,
and an upper bound on its cut conductance, require a finite amount of Joule
heat. For Lebesgue measure restricted to a pulse, `clock.real univ` is its
duration. No power-supply or wall-motion hypothesis is implicit here. -/
theorem ohmic_ribbon_pulse {T : Type*} [MeasurableSpace T] (clock : Measure T)
    [IsFiniteMeasure clock] (I power : T → ℝ) {floor conductance : ℝ}
    (hfloor : 0 ≤ floor) (hG : 0 < conductance) (hp : Integrable power clock)
    (hI : ∀ᵐ t ∂clock, floor ≤ |I t|)
    (hJ : ∀ᵐ t ∂clock, I t ^ 2 ≤ power t * conductance) :
    clock.real Set.univ * (floor ^ 2 / conductance) ≤ ∫ t, power t ∂clock := by
  have hpoint : ∀ᵐ t ∂clock, floor ^ 2 / conductance ≤ power t := by
    filter_upwards [hI, hJ] with t hi hj
    apply (div_le_iff₀ hG).mpr
    have habs := (sq_le_sq₀ hfloor (abs_nonneg (I t))).mpr hi
    rw [sq_abs] at habs
    exact habs.trans hj
  simpa only [integral_const, smul_eq_mul] using
    integral_mono_ae (integrable_const (floor ^ 2 / conductance)) hp hpoint

/-- The test (g·z)h - z(g·h) with h=e₁ is tangent to the actual
relative-velocity plane, including relativistic particle velocities.
The two vectors z and g may have completely different directions. -/
theorem relativistic_test_tangent (g₁ g₂ g₃ z₂ z₃ : ℝ) :
    g₁ * (g₂ * z₂ + g₃ * z₃) + g₂ * (-(z₂ * g₁)) + g₃ * (-(z₃ * g₁)) = 0 := by
  ring

/-- Expand the divergence in relative momentum. Equality of mixed
derivatives of the pair energy cancels both Hessian terms. Its drift
coefficient is independent of the chosen kinetic energy dispersion. -/
theorem relativistic_test_divergence {g₁ z₂ z₃ κ g₁₂ g₂₁ g₁₃ g₃₁ : ℝ}
    (h₂ : g₁₂ = g₂₁) (h₃ : g₁₃ = g₃₁) :
    g₁₂ * z₂ + g₁₃ * z₃ - (κ * g₁ + z₂ * g₂₁) - (κ * g₁ + z₃ * g₃₁) = -2 * κ * g₁ := by
  rw [h₂, h₃]
  ring

/-- Restore the collision constant and the two unnormalized number
densities after taking the integral under the probability law of a pair. -/
theorem entropy_drift_product {κ drift diss cost entropy coupling pairs : ℝ}
    (hΓ : 0 ≤ coupling) (hn : 0 ≤ pairs)
    (hdual : (2 * κ * drift) ^ 2 ≤ diss * cost)
    (hphys : entropy = coupling * pairs * diss) :
    4 * coupling * κ ^ 2 * pairs * drift ^ 2 ≤ entropy * cost := by
  have h := mul_le_mul_of_nonneg_left hdual (mul_nonneg hΓ hn)
  rw [hphys]
  linarith only [h]

/-- The ratio sqrt(r²-1)/r² in the inverse Beliaev–Budker eigenvalue is
at most one half, uniformly in the pair's relative Lorentz factor. -/
theorem inverse_kernel_factor {r : ℝ} (hr : 1 ≤ r) :
    2 * Real.sqrt (r ^ 2 - 1) ≤ r ^ 2 := by
  have hn : 0 ≤ r ^ 2 - 1 := by nlinarith only [hr, sq_nonneg (r - 1)]
  nlinarith only [sq_nonneg (Real.sqrt (r ^ 2 - 1) - 1), Real.sq_sqrt hn]

/-- The narrow launch's dimensionless bounds on the Lorentz factors,
relative speed and relative momentum per mass bound the dual cost in c⁵ units. -/
theorem launch_dual_cost {lorentz g z cost : ℝ} (hL : lorentz ≤ 1.041)
    (hg : 0 ≤ g) (hgu : g ≤ 0.280) (hz : 0 ≤ z) (hzu : z ≤ 0.291)
    (h : cost ≤ (1 / 2) * lorentz * g ^ 2 * z ^ 2) : cost < 0.0035 := by
  have h' : (1 / 2) * lorentz * g ^ 2 * z ^ 2 ≤ (1 / 2 : ℝ) * 1.041 * 0.280 ^ 2 * 0.291 ^ 2 := by
    gcongr
  linarith only [h, h']

/-- A conservative SI calibration of the coefficient of squared current,
when the electron-ion Coulomb logarithms are at least fifteen. The
entropy unit is kB, and current density is in amperes per square metre. -/
theorem si_coefficient {η : ℝ} (h :
    4 * 5e-54 / ((9.11e-31) ^ 2 * 0.0035 * (3e8) ^ 5 * (1.603e-19) ^ 2) ≤ η) :
    110000 < η := by
  linarith only [h]

/-- For singly charged D and T at local quasineutrality, the current
component squared is bounded by the sum of the two electron-ion drift
moments. Velocities are components along the current direction. -/
theorem fuel_current {d t e uD uT J : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hj : J = e * (d * uD + t * uT)) :
    J ^ 2 ≤ e ^ 2 * (d + t) * (d * uD ^ 2 + t * uT ^ 2) := by
  rw [hj]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg e) (mul_nonneg hd ht)) (sq_nonneg (uD - uT))]

/-- The spatial and temporal Cauchy bounds refer to an actual conduction
current. Holding a fixed nonzero current in a shrinking cross section
requires a larger integrated entropy allowance. -/
theorem required_area {area duration current perimeter coeff budget : ℝ}
    (hA : 0 < area)
    (hcost : duration * perimeter * coeff * current ^ 2 / area ≤ budget) :
    duration * perimeter * coeff * current ^ 2 ≤ budget * area :=
  (div_le_iff₀ hA).mp hcost

/-- A sealed elastic pulse with a nonzero conduction current sustained
for positive time cannot return to the same kinetic entropy. -/
theorem no_sealed_entropy_return {duration perimeter coeff current area produced : ℝ}
    (hT : 0 < duration) (hL : 0 < perimeter) (hc : 0 < coeff) (hI : current ≠ 0)
    (hA : 0 < area) (hl : duration * perimeter * coeff * current ^ 2 / area ≤ produced)
    (hclosed : produced ≤ 0) : False := by
  have hpos : 0 < duration * perimeter * coeff * current ^ 2 / area := by positivity
  exact (not_lt_of_ge hclosed) (hpos.trans_le hl)

/-- On an equipotential wall the integrated electrostatic identity for
Boltzmann densities bounds field energy and their nonnegative density
contrast by wall potential difference times total charge. Global
neutrality therefore forces both contributions to vanish. -/
theorem neutral_equipotential {field contrast potential charge : ℝ}
    (hF : 0 ≤ field) (hD : 0 ≤ contrast) (hQ : charge = 0)
    (hidentity : field + contrast = potential * charge) : field = 0 ∧ contrast = 0 := by
  rw [hQ, mul_zero] at hidentity
  constructor <;> linarith only [hF, hD, hidentity]

end PlasmaLean.Kinetic.CollisionalCurrentEntropy
