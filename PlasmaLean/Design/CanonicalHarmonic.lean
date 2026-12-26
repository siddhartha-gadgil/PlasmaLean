/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicIsobaricSlab
public import PlasmaLean.Design.GyrophaseDensity

/-! # A canonical harmonic preserving scalar pressure and current

The four moment columns correspond to number, transverse current, scalar
pressure, and incident energy. The Bessel-kernel identification and the
rank of these columns on a regular cost boundary are given in N-405.
-/

public section
namespace PlasmaLean.Design.CanonicalHarmonic
open Matrix MeasureTheory

/-- On a level of the exact relativistic gyrophase-averaged energy cost,
the reciprocal Lorentz factor is rational in transverse momentum. -/
theorem level_identity {t a gamma : ℝ} (tpos : t ≠ 0) (gpos : gamma ≠ 0)
    (level : t * (1 - 1 / gamma) = a) :
    (1 / gamma = (t - a) / t) ∧ (gamma * (t - a) = t) := by
  constructor
  · apply (eq_div_iff tpos).2
    linarith
  · field_simp at level
    nlinarith

/-- After removal of the pole term, the odd part of the current kernel
forces its coefficient to vanish. -/
theorem odd_current_column {a t j b common : ℝ}
    (level : a ≠ 0) (nonzero : j ≠ 0)
    (atPos : common + b * (t - a) * j = 0)
    (atNeg : common + b * (-t - a) * (-j) = 0) :
    b = 0 := by
  have hz : b * a * j = 0 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right nonzero)).resolve_right level

/-- An invertible four-packet moment matrix realizes any desired heat
coefficient with the other three coefficients exactly zero. -/
theorem four_packets (A : Matrix (Fin 4) (Fin 4) ℝ) (rank : A.det ≠ 0)
    (heat : ℝ) :
    ∃ weight : Fin 4 → ℝ, A *ᵥ weight = (![0, 0, 0, heat] : Fin 4 → ℝ) := by
  let rhs : Fin 4 → ℝ := ![0, 0, 0, heat]
  refine ⟨A⁻¹ *ᵥ rhs, ?_⟩
  simp [rhs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr rank)]

/-- The linear heat saving dominates the quadratic cost of opening the
occupation reserve on thin level bands. -/
theorem strict_gain {optimal base perturbed ε price saving : ℝ}
    (positive : 0 < ε) (width : price * ε < saving)
    (headroom : base ≤ optimal + price * ε ^ 2)
    (harmonic : perturbed ≤ base - saving * ε) :
    perturbed < optimal := by
  have h := mul_lt_mul_of_pos_right width positive
  linarith

/-- A feasible angular weight cannot improve the dual absolute residual
at any pitch. The sign of that residual attains the pointwise bound. -/
theorem dual_residual {F residual : ℝ} (bounded : |F| ≤ 1) :
    F * residual ≤ |residual| := by
  calc
    F * residual ≤ |F * residual| := le_abs_self _
    _ = |F| * |residual| := abs_mul _ _
    _ ≤ 1 * |residual| := mul_le_mul_of_nonneg_right bounded (abs_nonneg _)
    _ = _ := one_mul _

/-- A bounded pitch competitor cannot beat the sign of a dual residual
when their constraint moments agree. The affine combination of the moment
kernels is represented by `constraint`. -/
theorem optimal_angular_sign {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {other extremal heat constraint : α → ℝ}
    (feasible : ∀ᵐ x ∂μ, |other x| ≤ 1)
    (signChoice : ∀ᵐ x ∂μ,
      extremal x * (heat x - constraint x) = |heat x - constraint x|)
    (hi : Integrable (fun x => (other x - extremal x) * heat x) μ)
    (ci : Integrable (fun x => (other x - extremal x) * constraint x) μ)
    (sameMoments : (∫ x, (other x - extremal x) * constraint x ∂μ) = 0) :
    (∫ x, (other x - extremal x) * heat x ∂μ) ≤ 0 := by
  rw [← sameMoments]
  apply integral_mono_ae hi ci
  filter_upwards [feasible, signChoice] with x bound optimal
  have cmp := dual_residual (residual := heat x - constraint x) bound
  linarith

/-- The two cuts spend exactly half the pitch measure and half its
quadratic moment. These are the long-wavelength number and stress constraints. -/
theorem angular_cut_moments :
    let u := (Real.sqrt 5 - 1) / 4
    let v := (Real.sqrt 5 + 1) / 4
    v - u = 1 / 2 ∧ v ^ 3 - u ^ 3 = 1 / 2 := by
  dsimp
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- A rational lower bound suffices for three-percent material power
leverage in the long-wavelength shell calculation. -/
theorem limiting_leverage {hi lo : ℝ}
    (upperRadical : 3.8042 ≤ hi) (lowerRadical : lo ≤ 2.3512) :
    0.03 < (hi - lo) / (2 * Real.pi) - 1 / 5 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have q : (0.03 + 1 / 5 : ℝ) < (hi - lo) / (2 * Real.pi) := by
    apply (lt_div_iff₀ hp).2
    linarith [Real.pi_lt_d2]
  linarith

/-- Truncating the nonrelativistic pitch fill and redilating to its
original count stays below the electron power allowance in SI units. -/
theorem truncated_pitch_power :
    593 * (1.67 / 1.505 : ℝ) ^ 2 * (8 / Real.pi ^ 2) / (1 - 0.00064) ^ 2 < 593 := by
  have hp := Real.pi_gt_d4
  have sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hp (by norm_num) (by decide)
  have pi2 : 0 < Real.pi ^ 2 := by positivity
  field_simp
  nlinarith

/-- At the stated neutral count this finite target still satisfies the
100 eV per-particle ceilings. -/
theorem pressure_window :
    (535000 : ℝ) < 2 * (1.67 * 10 ^ 22) * 100 * (1.602176634 / 10 ^ 19) := by
  norm_num

end PlasmaLean.Design.CanonicalHarmonic
