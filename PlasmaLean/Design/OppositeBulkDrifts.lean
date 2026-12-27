/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DriftingThermalWall
public import PlasmaLean.Design.GyrotropicIsobaricSlab

/-!
# Oppositely drifting BGK equilibria in a shaped-wall collar

The N-370 preparation limits every common electron gain minorant in an
instantaneous layer. A separate tangent boost preserves the material flux
margin even when the actual wall momentum exceeds the N-365 drift budget.
-/

public section
noncomputable section
namespace PlasmaLean.Design.OppositeBulkDrifts
open MeasureTheory

/-- A boost of the energy and the parallel momentum, using units c=1.
The orthogonal momentum stays fixed. -/
theorem boost_mass_shell {γ β E s : ℝ} (unit : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (E - β * s)) ^ 2 - (γ * (s - β * E)) ^ 2 = E ^ 2 - s ^ 2 := by
  calc
    _ = (E ^ 2 - s ^ 2) * (γ ^ 2 * (1 - β ^ 2)) := by ring
    _ = _ := by rw [unit, mul_one]

/-- An isotropic proper stress produces the desired raw pressure for the
indicated squared spatial four-velocity. -/
theorem tune_pressure {H p proper : ℝ} (enthalpy : H ≠ 0) :
    proper + (3 * (p - proper) / H) * H / 3 = p := by field_simp; ring

/-- The normalized scalar phase density at a lab momentum. The tilt term
is the signed Γ w·p, and norm is the common proper density divided by the
proper kinetic-energy partition function. -/
def gain (norm γ rest K tilt T : ℝ) : ℝ :=
  norm * Real.exp ((rest - γ * (rest + K) + tilt) / T)

/-- Opposite tilts remove their cross term exactly in the product. -/
theorem gain_product (norm γ rest K tilt T : ℝ) :
    gain norm γ rest K tilt T * gain norm γ rest K (-tilt) T =
      (gain norm γ rest K 0 T) ^ 2 := by
  unfold gain
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
  congr 1
  · ring
  · congr 1
    push_cast
    ring

/-- Every profile below both *normalized* gains is bounded by the proper
radial gain times a uniform rest-mass exponential debit. -/
theorem common_gain {f norm γ rest K tilt T : ℝ} (hn : 0 ≤ norm) (hg : 1 ≤ γ)
    (hk : 0 ≤ K) (ht : 0 < T)
    (plus : f ≤ gain norm γ rest K tilt T)
    (minus : f ≤ gain norm γ rest K (-tilt) T) :
    f ≤ Real.exp (-((γ - 1) * rest / T)) * (norm * Real.exp (-K / T)) := by
  have neutral : f ≤ gain norm γ rest K 0 T := by
    by_cases sign : tilt ≤ 0
    · apply plus.trans
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ht.le)) hn
    · apply minus.trans
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ht.le)) hn
  apply neutral.trans
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hn
  apply Real.exp_le_exp.mpr
  rw [← neg_div, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hg) hk]) ht.le

/-- Exact envelope integration with any nonnegative measurement weight
absorbed into the measure. This includes K times one-way crossing speed. -/
theorem common_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f radial : X → ℝ) {debit : ℝ} (hf : Integrable f μ) (hr : Integrable radial μ)
    (point : ∀ᵐ x ∂μ, f x ≤ Real.exp (-debit) * radial x) :
    (∫ x, f x ∂μ) ≤ Real.exp (-debit) * ∫ x, radial x ∂μ := by
  simpa only [integral_const_mul] using
    integral_mono_ae hf (hr.const_mul (Real.exp (-debit))) point

/-- K ≤ p²/(2m) yields the Gaussian lower partition bound. Its square
already suffices to resolve the Pauli occupation with a strict margin. -/
theorem peak_occupation {Z : ℝ} (positive : 0 ≤ Z)
    (gaussian : (2 * 3.1415 * 9.109e-31 * (0.0008 * 1.602176634e-19) : ℝ) ^ 3 ≤ Z ^ 2) :
    4e22 * 6.62607015e-34 ^ 3 < 0.294 * 2 * Z := by
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  nlinarith only [gaussian]

/-- Rounded proper enthalpy bounds for the specified neutral e/D/T mixture.
Rest mass is in kilograms and all pressures and energy densities are in Pa. -/
theorem enthalpy_trial {U : ℝ} (energyLo : 0 ≤ U) (energyHi : U ≤ 3 * 10.2539304576) :
    let H := (4e22 * 9.1093837139e-31 + 2e22 * 3.3435837768e-27 +
      2e22 * 5.0073567512e-27) * 299792458 ^ 2 + U + 10.2539304576
    1.50141769e13 < H ∧ H < 1.50141770e13 := by
  dsimp
  constructor <;> linarith

/-- The exact retuning uses the enthalpy, so the two plateaus have precisely
the same pressure as the independent material preparation. -/
theorem boost_trial {H : ℝ} (hl : 1.50141769e13 < H) (hu : H < 1.50141770e13) :
    let y := 3 * (480652.9902 - 10.2539304576) / H
    9.60377e-8 < y ∧ y < 9.60379e-8 := by
  dsimp
  have pos : 0 < H := by linarith
  constructor
  · apply (lt_div_iff₀ pos).mpr
    linarith
  · apply (div_lt_iff₀ pos).mpr
    linarith

/-- From γ²-1=y, rational bounds give the rest-mass exponential loss
without subtracting nearly equal floating-point values. -/
theorem debit_trial {γ : ℝ} (hg : 1 ≤ γ)
    (lo : 9.60377e-8 < γ ^ 2 - 1) (hi : γ ^ 2 - 1 < 9.60379e-8) :
    30.67 < (γ - 1) * (9.1093837139e-31 * 299792458 ^ 2) /
      (0.0008 * 1.602176634e-19) := by
  have slow : γ < 1.00000005 := by nlinarith [sq_nonneg (γ - 1)]
  have diff : 9.60377e-8 < (γ - 1) * 2.00000005 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr slow.le)]
  apply (lt_div_iff₀ (by norm_num : 0 < (0.0008 * 1.602176634e-19 : ℝ))).mpr
  linarith only [diff]

/-- Each temperature sensor reads below 90 eV, including the heavy tritons.
The input upper bound uses mean K ≤ 3T and the proper pressure nT. -/
theorem species_thermometer {m γ y h : ℝ} (mass : m ≤ 5.00736e-27)
    (enth : h ≤ m * 299792458 ^ 2 + 4 * (0.0008 * 1.602176634e-19))
    (pos : 0 ≤ y) (hi : y ≤ 9.60379e-8) (hg : 1 ≤ γ) :
    (0.0008 * 1.602176634e-19 + y * h / 3) / (γ * 1.602176634e-19) < 90 := by
  have bound : h ≤ 5.00736e-27 * 299792458 ^ 2 + 4 * (0.0008 * 1.602176634e-19) := by
    linarith
  have upper := mul_le_mul_of_nonneg_left bound pos
  apply (div_lt_iff₀ (by positivity : 0 < γ * 1.602176634e-19)).mpr
  linarith

/-- A conservative numerical upper bound for the whole common one-way
energy flux, even with unbounded momentum support. -/
theorem entire_flux_trial {d Q radial : ℝ} (debit : 30.67 ≤ d)
    (base : radial ≤ 3 / 4 * 4e22 * 299792458 * (0.0008 * 1.602176634e-19))
    (comp : Q ≤ Real.exp (-d) * radial) : Q < 0.00007 := by
  have e1 : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have e30 := pow_lt_pow_left₀ e1 (by norm_num : (0 : ℝ) ≤ 2.718)
    (by norm_num : (30 : ℕ) ≠ 0)
  rw [← Real.exp_natCast_mul] at e30
  norm_num at e30
  have part : (1.67 : ℝ) ≤ Real.exp 0.67 := by linarith [Real.add_one_le_exp (0.67 : ℝ)]
  have exp_split : Real.exp (30.67 : ℝ) = Real.exp 30 * Real.exp 0.67 := by
    rw [← Real.exp_add]; norm_num
  have expo : 1.7e13 < Real.exp d := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr debit)
    rw [exp_split]
    nlinarith [mul_le_mul_of_nonneg_left part (Real.exp_pos (30 : ℝ)).le]
  have comparison := comp.trans (mul_le_mul_of_nonneg_left base (Real.exp_pos _).le)
  rw [Real.exp_neg, inv_mul_eq_div] at comparison
  have h := (le_div_iff₀ (Real.exp_pos d)).mp comparison
  by_contra! big
  nlinarith [mul_le_mul_of_nonneg_right big (Real.exp_pos d).le]

/-- Every normalized gain minorant for both plateaus carries less than the
quoted one-way flux. Its shape and support may be completely arbitrary. -/
theorem opposite_plateau_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f K tilt : X → ℝ) {γ rest norm T : ℝ} (hg : 1 ≤ γ)
    (hn : 0 ≤ norm) (ht : 0 < T) (hk : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hf : Integrable f μ) (hr : Integrable (fun x => norm * Real.exp (-(K x) / T)) μ)
    (plus : ∀ᵐ x ∂μ, f x ≤ gain norm γ rest (K x) (tilt x) T)
    (minus : ∀ᵐ x ∂μ, f x ≤ gain norm γ rest (K x) (-(tilt x)) T)
    (debit : 30.67 ≤ (γ - 1) * rest / T)
    (radial : (∫ x, norm * Real.exp (-(K x) / T) ∂μ) ≤
      3 / 4 * 4e22 * 299792458 * (0.0008 * 1.602176634e-19)) :
    (∫ x, f x ∂μ) < 0.00007 := by
  apply entire_flux_trial debit radial
  apply common_flux _ _ _ hf hr
  filter_upwards [hk, plus, minus] with x pos lower upper
  exact common_gain hn hg pos ht lower upper

/-- After mass-shell change of variables the lab count is Γ times the
proper count. The radial proper law kills its signed tangential correction. -/
theorem lab_number {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rest correction : X → ℝ) (hr : Integrable rest μ)
    (hc : Integrable correction μ) (odd : (∫ x, correction x ∂μ) = 0) (γ : ℝ) :
    (∫ x, γ * (rest x + correction x) ∂μ) = γ * ∫ x, rest x ∂μ := by
  rw [integral_const_mul, integral_add hr hc, odd, add_zero]

/-- Convex mixing preserves any upper bound on a linear raw moment,
including a species pressure bounded by a fixed multiple of its density. -/
theorem mix_bound {t a b A B : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (left : a ≤ A) (right : b ≤ B) :
    (1 - t) * a + t * b ≤ (1 - t) * A + t * B := by
  exact add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left right lo)

/-- The cube relations for the unsmoothed electron and half-density ion
Fermi radii bound their summed one-way mass flux without a velocity cutoff. -/
theorem material_ball_trial {Re Ri : ℝ}
    (el : Re ^ 3 ≤ 3 * 1.505e22 * 6.62607015e-34 ^ 3 / (8 * 3.1415))
    (ion : Ri ^ 3 ≤ 3 * 0.7525e22 * 6.62607015e-34 ^ 3 / (8 * 3.1415)) :
    3 / 16 * (1.505e22 * Re + 2 * 0.7525e22 * Ri) < 0.0000408 := by
  have he : Re < 8.056e-27 := by
    by_contra! high
    have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8.056e-27) high 3
    linarith
  have hi : Ri < 6.394e-27 := by
    by_contra! high
    have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.394e-27) high 3
    linarith
  linarith

/-- Rational bounds for a 100 m/s tangent boost, using the exact Lorentz
factor and the positive quadratic correction to γ². -/
theorem material_gamma_trial {γ : ℝ}
    (eqn : γ ^ 2 * (299792458 ^ 2 - 10000) = 299792458 ^ 2) :
    γ < 1.00000000000006 ∧ (γ - 1) * 299792458 ^ 2 < 5001 := by
  constructor <;> nlinarith only [eqn, sq_nonneg (γ - 1)]

/-- Boosting the even material law retains the cap at 100 m/s. M is the
proper one-way mass flux, including both ions as well as electrons. -/
theorem boosted_wall_trial {γ Q M : ℝ} (hg : 1 ≤ γ) (gmax : γ ≤ 1.00000000000006)
    (debit : (γ - 1) * 299792458 ^ 2 ≤ 5001) (base : Q ≤ 596)
    (nonneg : 0 ≤ M) (crossing : M ≤ 0.0000411) :
    γ * Q + (γ - 1) * 299792458 ^ 2 * M < 597 := by
  have h₁ := mul_le_mul_of_nonneg_left base (show 0 ≤ γ by linarith)
  have h₂ := mul_le_mul_of_nonneg_right debit nonneg
  linarith only [h₁, h₂, gmax, crossing]

/-- Under the tangent boost the lab momentum per unit rest-mass density
is at least the chosen boost speed when the original law had no flow. -/
theorem boosted_momentum {H ρ γ w c2 : ℝ} (hρ : 0 < ρ) (hc : 0 < c2)
    (hg : 1 ≤ γ) (hw : 0 ≤ w) (energy : ρ * c2 ≤ H) :
    w ≤ γ * w * H / (ρ * c2) := by
  apply (le_div_iff₀ (mul_pos hρ hc)).mpr
  have h₁ := mul_le_mul_of_nonneg_left energy hw
  have h₂ := mul_le_mul_of_nonneg_right hg (mul_nonneg hw (by linarith [mul_pos hρ hc] : 0 ≤ H))
  linarith

end PlasmaLean.Design.OppositeBulkDrifts
