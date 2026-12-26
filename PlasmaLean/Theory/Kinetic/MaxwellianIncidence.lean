/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.IsotropicWall
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all PlasmaLean.Theory.Kinetic.IsotropicWall

/-!
# One-way power from a Maxwellian velocity trace

For a zero-drift nonrelativistic Maxwellian at a stationary wall, the incident
particle flux is n sqrt(Θ/(2πm)) and each crossing carries mean kinetic energy
2Θ. Here Θ is energy in joules. The energy measure is the radial spectrum used
by IsotropicWall, whose hemisphere cosine and radial Jacobian fix the factors
of π and mass. Elastic reflection may return this entire one-way power.
-/
public section
noncomputable section
namespace PlasmaLean.IsotropicWall
open MeasureTheory Set

/-- Three-dimensional velocity-space normalization of a Maxwellian of number density n. -/
@[expose] def maxwellianPrefactor (n m Θ : ℝ) : ℝ :=
  n * (m / (2 * Real.pi * Θ)) * Real.sqrt (m / (2 * Real.pi * Θ))

/-- Integrating the isotropic velocity density over three Cartesian velocities gives n. -/
theorem maxwellianPrefactor_normalizes (n : ℝ) {m Θ : ℝ} (hm : 0 < m) (hΘ : 0 < Θ) :
    (∫ v : EuclideanSpace ℝ (Fin 3),
      maxwellianPrefactor n m Θ * Real.exp (-(m / (2 * Θ)) * ‖v‖ ^ 2)) = n := by
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hx : 0 < m / (2 * Real.pi * Θ) := by positivity
  have heq : Real.pi / (m / (2 * Θ)) = (m / (2 * Real.pi * Θ))⁻¹ := by
    field_simp
  rw [heq, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (inv_pos.mpr hx), Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  unfold maxwellianPrefactor
  field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']

/-- Maxwellian energy spectrum F(E)dE, with the energy origin at the wall. -/
@[expose] def maxwellianSpecies (n Θ m q : ℝ) (hm : 0 < m) : Species where
  mass := m
  mass_pos := hm
  charge := q
  spectrum := (volume.restrict (Ioi 0)).withDensity fun E : ℝ =>
    ENNReal.ofReal (maxwellianPrefactor n m Θ * Real.exp (-(Θ⁻¹ * E)))

private theorem maxwellian_kinetic_moment (n Θ m q : ℝ) (hn : 0 ≤ n) (hm : 0 < m)
    (hΘ : 0 < Θ) (k : ℕ) :
    (∫ E, (maxwellianSpecies n Θ m q hm).kinetic 0 E ^ k
      ∂(maxwellianSpecies n Θ m q hm).spectrum) =
      maxwellianPrefactor n m Θ * (Θ ^ (k + 1) * (k.factorial : ℝ)) := by
  simp only [Species.kinetic, mul_zero, sub_zero]
  change (∫ E : ℝ, (max E 0) ^ k ∂(volume.restrict (Ioi 0)).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ E : ℝ in Ioi 0, E ^ k * Real.exp (-(Θ⁻¹ * E))) =
      Θ ^ (k + 1) * (k.factorial : ℝ) := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (k : ℝ) + 1) (r := Θ⁻¹) (by positivity) (by positivity)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, one_div, inv_inv,
      ← Nat.cast_succ] at hg
    simpa only [Real.rpow_natCast] using hg
  rw [← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  have hpre : 0 ≤ maxwellianPrefactor n m Θ := by unfold maxwellianPrefactor; positivity
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hpre (Real.exp_pos _).le), smul_eq_mul,
    max_eq_left (le_of_lt hE)]
  ring

/-- The radial kinetic-energy flux kernel is integrable, including in the empty trace. -/
theorem maxwellian_fluxFinite (n Θ m q : ℝ) (hn : 0 ≤ n) (hm : 0 < m) (hΘ : 0 < Θ) :
    (maxwellianSpecies n Θ m q hm).FluxFinite 0 := by
  rcases hn.eq_or_lt with rfl | hn'
  · simp [Species.FluxFinite, maxwellianSpecies, maxwellianPrefactor]
  · by_contra h
    have hzero := integral_undef h
    have he := maxwellian_kinetic_moment n Θ m q hn'.le hm hΘ 2
    rw [hzero] at he
    have hpre : 0 < maxwellianPrefactor n m Θ := by unfold maxwellianPrefactor; positivity
    exact (ne_of_gt (by positivity : 0 < maxwellianPrefactor n m Θ *
      (Θ ^ (2 + 1 : ℕ) * ((2 : ℕ).factorial : ℝ)))) he.symm

/-- One-way particle number per unit area and time for an isotropic energy spectrum.
The angular integral is π and the radial volume/normal-speed factor is v³ dv. -/
@[expose] def Species.incidentNumber (s : Species) (φ : ℝ) : ℝ :=
  (2 * Real.pi / s.mass ^ 2) * ∫ E, s.kinetic φ E ∂s.spectrum

private theorem maxwellian_speed_factor {m Θ : ℝ} (hm : 0 < m) (hΘ : 0 < Θ) :
    Θ / m * Real.sqrt (m / (2 * Real.pi * Θ)) = Real.sqrt (Θ / (2 * Real.pi * m)) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- Maxwellian incident particle number, from the first energy moment. -/
theorem maxwellian_incidentNumber (n Θ m q : ℝ) (hn : 0 ≤ n) (hm : 0 < m) (hΘ : 0 < Θ) :
    (maxwellianSpecies n Θ m q hm).incidentNumber 0 = n * Real.sqrt (Θ / (2 * Real.pi * m)) := by
  have h := maxwellian_kinetic_moment n Θ m q hn hm hΘ 1
  simp only [pow_one] at h
  rw [Species.incidentNumber, h, ← maxwellian_speed_factor hm hΘ]
  change 2 * Real.pi / m ^ 2 * _ = _
  norm_num [maxwellianPrefactor]
  field_simp

/-- Maxwellian one-way kinetic energy flux in W/m² from the actual isotropic trace. -/
theorem maxwellian_incident (n Θ m q : ℝ) (hn : 0 ≤ n) (hm : 0 < m) (hΘ : 0 < Θ) :
    (maxwellianSpecies n Θ m q hm).incident 0 =
      2 * (n * Θ) * Real.sqrt (Θ / (2 * Real.pi * m)) := by
  rw [Species.incident, maxwellian_kinetic_moment n Θ m q hn hm hΘ 2,
    ← maxwellian_speed_factor hm hΘ]
  change 2 * Real.pi / m ^ 2 * _ = _
  norm_num [maxwellianPrefactor, Nat.factorial]
  field_simp

/-- The energy carried across the wall is 2Θ times the number of crossings.
This equality also covers zero density. -/
theorem maxwellian_energy_per_crossing (n Θ m q : ℝ) (hn : 0 ≤ n) (hm : 0 < m)
    (hΘ : 0 < Θ) :
    (maxwellianSpecies n Θ m q hm).incident 0 =
      2 * Θ * (maxwellianSpecies n Θ m q hm).incidentNumber 0 := by
  rw [maxwellian_incident n Θ m q hn hm hΘ, maxwellian_incidentNumber n Θ m q hn hm hΘ]
  ring

/-- Reference hot electron trace with density (1−β)·10²⁰ m⁻³, temperature
(1−δ)·10 keV/(1−β) and initial hot pressure (1−δ)·160217.6634 Pa.
Its equality supplies the incidence premise of the nominal design theorem. -/
theorem nominal_hot_maxwellian_incidence {β δ m : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ≤ 1 / 100) (hm : 0 < m) (q : ℝ) :
    (maxwellianSpecies ((1 - β) * 10 ^ 20) ((1 - δ) * 1.602176634e-15 / (1 - β))
      m q hm).incident 0 =
    2 * ((1 - δ) * 160217.6634) *
      Real.sqrt (((1 - δ) * 1.602176634e-15 / (1 - β)) / (2 * Real.pi * m)) := by
  have hb : 0 < 1 - β := sub_pos.mpr hβ.2
  have hd : 0 < 1 - δ := by linarith
  rw [maxwellian_incident _ _ _ _ (by positivity) hm (by positivity)]
  congr 2
  field_simp
  ring

end PlasmaLean.IsotropicWall
