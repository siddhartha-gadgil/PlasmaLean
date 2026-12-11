/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HotCoreThermometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Material incidence from a toroidal-angular-momentum population -/

public section
namespace PlasmaLean.Design.ToroidalMomentumExposure

open Real MeasureTheory

/-- The incoming part of a tilted poloidal circle dominates its signed
integral on the half facing the meridional normal. No pitch parity is needed. -/
theorem positive_circle (a b : ℝ) :
    b / π + a / 2 ≤ (∫ φ in (-(π / 2))..(3 * π / 2), max (b * cos φ + a) 0) / (2 * π) := by
  let f (φ : ℝ) := b * cos φ + a
  let g (φ : ℝ) := max (f φ) 0
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := cf.max continuous_const
  have cmp := intervalIntegral.integral_mono_on (μ := volume)
    (show -(π / 2) ≤ π / 2 by linarith [pi_pos])
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)
    (fun x _ => show f x ≤ g x from le_max_left _ _)
  have tail : 0 ≤ ∫ φ in (π / 2)..(3 * π / 2), g φ :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) (fun _ _ => le_max_right _ _)
  have connection := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (cg.intervalIntegrable (-(π / 2)) (π / 2)) (cg.intervalIntegrable (π / 2) (3 * π / 2))
  have eval : (∫ φ in (-(π / 2))..(π / 2), f φ) = 2 * b + π * a := by
    unfold f
    have continuousTerm : Continuous (fun φ : ℝ => b * cos φ) := by fun_prop
    rw [intervalIntegral.integral_add (continuousTerm.intervalIntegrable _ _)
      ((continuous_const : Continuous (fun _ : ℝ => a)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_cos, intervalIntegral.integral_const]
    simp [sin_neg, sin_pi_div_two, smul_eq_mul]
    ring
  rw [eval] at cmp
  apply (le_div_iff₀ (by positivity : 0 < 2 * π)).mpr
  have value : (b / π + a / 2) * (2 * π) = 2 * b + π * a := by field_simp
  rw [value]
  exact show _ ≤ ∫ φ in (-(π / 2))..(3 * π / 2), g φ from by linarith only [cmp, tail, connection]

/-- The phase-space Jacobian of u = R times pitch scales the old population
by Rc/R. Larger toroidal radii also open up its meridional velocities. -/
theorem pitch_spread {R Rc u : ℝ} (core : 0 ≤ Rc)
    (pitch : |u| ≤ Rc) :
    sqrt (1 - (Rc / R) ^ 2) ≤ sqrt (1 - (u / R) ^ 2) := by
  apply Real.sqrt_le_sqrt
  have hsq := sq_le_sq.mpr (by simpa [abs_of_nonneg core] using pitch : |u| ≤ |Rc|)
  have frac := div_le_div_of_nonneg_right hsq (sq_nonneg R)
  rw [div_pow, div_pow]
  linarith

/-- On the outer material band R/ell ≥ N+0.49, every occupied core pitch
has a positive meridional speed fraction of order one over sqrt N. -/
theorem outer_spread {N R : ℝ} (size : 1 ≤ N) (outer : N + 0.49 ≤ R) :
    0.98 ≤ sqrt (1 - (N / R) ^ 2) * sqrt (N + 1) := by
  have hR : 0 < R := by linarith
  have hN : 0 ≤ N / R := by positivity
  have hs : N / R ≤ 1 := (div_le_one hR).mpr (by linarith)
  have hr : 0 ≤ 1 - (N / R) ^ 2 := by nlinarith [mul_self_le_mul_self hN hs]
  have hr2 : (N + 0.49) ^ 2 ≤ R ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) outer 2
  have H : 0.98 ^ 2 * R ^ 2 ≤ (R ^ 2 - N ^ 2) * (N + 1) := by
    nlinarith only [mul_le_mul_of_nonneg_left hr2 (show 0 ≤ N + 1 - 0.98 ^ 2 by linarith),
      size, sq_nonneg N]
  have H' : 0.98 ^ 2 ≤ (1 - (N / R) ^ 2) * (N + 1) := by
    apply (le_of_mul_le_mul_right (a := R ^ 2) _ (sq_pos_of_pos hR))
    convert H using 1
    field_simp
  have nonneg := mul_nonneg (sqrt_nonneg (1 - (N / R) ^ 2)) (sqrt_nonneg (N + 1))
  have sqr : (sqrt (1 - (N / R) ^ 2) * sqrt (N + 1)) ^ 2 =
      (1 - (N / R) ^ 2) * (N + 1) := by
    rw [mul_pow, sq_sqrt hr, sq_sqrt (by linarith)]
  nlinarith only [H', sqr, nonneg]

/-- Bounded weak shaping also preserves the pitch-coordinate density factor. -/
theorem outer_jacobian {N R : ℝ} (size : 101 ≤ N) (pos : 0 < R)
    (wall : R ≤ N + 1.00034) : 0.99 ≤ N / R := by
  apply (le_div_iff₀ pos).mpr
  linarith only [size, wall]

/-- Projection of an almost-meridional material normal on the meridional
plane; the outer third of the reference area is sufficient. -/
theorem meridional_area {nφ area : ℝ} (tilt : |nφ| ≤ 0.01) (patch : 0.99 / 3 ≤ area) :
    0.32 ≤ area * sqrt (1 - nφ ^ 2) := by
  have hsq : nφ ^ 2 ≤ 0.01 ^ 2 := sq_le_sq.mpr (by
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.01)])
  have h : 0.99 ≤ sqrt (1 - nφ ^ 2) := by
    have rad : 0 ≤ 1 - nφ ^ 2 := by linarith
    nlinarith only [sq_sqrt rad, sqrt_nonneg (1 - nφ ^ 2), hsq]
  have prod := mul_le_mul patch h (by norm_num) (by linarith)
  linarith only [prod]

/-- The toroidal drift term integrates to zero over every band selected
by cylindrical radius. The remaining material signal is a gross-energy cost. -/
theorem wall_power {N power gross missing toroidal : ℝ}
    (hot : 4 * 8e12 < power) (balance : toroidal = 0)
    (transport : (0.99 * 0.98 * 0.32 / π) * power + toroidal ≤
      (gross + missing) * sqrt (N + 1)) :
    3.16e12 < (gross + missing) * sqrt (N + 1) := by
  have pos : 0 < 0.99 * 0.98 * 0.32 / π := by positivity
  have cmp := mul_lt_mul_of_pos_left hot pos
  have margin : (3.16e12 : ℝ) < (0.99 * 0.98 * 0.32 / π) * (4 * 8e12) := by
    field_simp
    linarith only [pi_lt_d4]
  linarith only [transport, balance, cmp, margin]

/-- The operating cap sets a dimensionless aspect-ratio requirement, independent
of uniform physical dilation. This is necessary when the template is transmitted. -/
theorem aspect_requirement {N gross : ℝ} (size : 1 ≤ N) (cap : gross ≤ 600)
    (wall : 3.16e12 < gross * sqrt (N + 1)) : 2.77e19 < N + 1 := by
  have cmp := mul_le_mul_of_nonneg_right cap (sqrt_nonneg (N + 1))
  have root : 5266600000 < sqrt (N + 1) := by linarith only [wall, cmp]
  nlinarith only [sq_sqrt (show 0 ≤ N + 1 by linarith),
    mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 5266600000) root]

/-- Project the relativistic supporting line on a meridional pressure moment.
Its angular weight may be correlated arbitrarily with particle energy. -/
theorem meridional_support {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s y w : X → ℝ) {M z : ℝ} (hm : 0 ≤ M)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : Integrable (fun x => s x * w x) μ)
    (hi : Integrable (fun x => s x * y x * w x) μ)
    (shell : ∀ᵐ x ∂μ, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2 ∧
      0 ≤ w x ∧ w x ≤ 1) :
    z * (3 + z ^ 4) * (∫ x, s x * w x ∂μ) - 4 * M * z ^ 3 ≤
      2 * (1 + z ^ 4) * ∫ x, s x * y x * w x ∂μ := by
  have h := integral_mono_ae ((hs.const_mul (z * (3 + z ^ 4))).sub
    (integrable_const (4 * M * z ^ 3))) (hi.const_mul (2 * (1 + z ^ 4))) (by
      filter_upwards [shell] with x hx
      obtain ⟨hy, hy1, hshell, hpos, hcap⟩ := hx
      have raw := HotElectronAccommodation.mass_shell_support hm hy hy1 hz hz1 hshell
      have scaled := mul_le_mul_of_nonneg_right raw hpos
      have stock := mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ 4 * M * z ^ 3)
      simp only [Pi.sub_apply]
      linarith only [scaled, stock])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hs.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    integral_const_mul] at h
  simpa [Measure.real] using h

/-- A finite area-time mean cap bounds the meridional pressure per reference
electron count. Moments use keV, so the conclusion is 0.015 eV. -/
theorem meridional_thermometer {M pressure moment gross missing : ℝ}
    (mass : M ≤ 512) (line : 0.000085 * (3 + 0.000085 ^ 4) * pressure -
      4 * M * 0.000085 ^ 3 ≤ 2 * (1 + 0.000085 ^ 4) * moment)
    (observed : 4.84e11 * moment ≤ gross + missing) (cap : gross + missing ≤ 600) :
    pressure < 0.000015 := by linarith only [mass, line, observed, cap]

/-- The density floor and the normal and area factors supply the physical
multiplier in SI units for the dimensionless relativistic moment in keV. -/
theorem meridional_conversion :
    (4.84e11 : ℝ) < (0.32 * 0.99 / π) * 1e20 * 1.602176634e-16 * 299792458 := by
  field_simp
  linarith only [pi_lt_d4]

/-- An isotropic core pressure tensor at the specified electron temperature
gives a scale-independent wall exclusion, including energy-dependent pitches. -/
theorem isotropic_tensor_wall {M pressure moment gross missing : ℝ} (mass : M ≤ 512)
    (thermal : 30 ≤ pressure) (line : 0.12 * (3 + 0.12 ^ 4) * pressure -
      4 * M * 0.12 ^ 3 ≤ 2 * (1 + 0.12 ^ 4) * moment)
    (observed : 4.84e11 * moment ≤ gross + missing) : 1.75e12 < gross + missing := by
  linarith only [mass, thermal, line, observed]

/-- A permitted canonical momentum shift puts the wall pitch between the
core pitch and another physical pitch. Concavity preserves meridional stress. -/
theorem shifted_pitch {ratio x d : ℝ} (lo : 0 ≤ ratio) (hi : ratio ≤ 1) (shift : |d| ≤ 1) :
    ratio * (1 - x ^ 2) ≤ 1 - (ratio * x + (1 - ratio) * d) ^ 2 := by
  have ds : d ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using shift)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 - d ^ 2 by linarith),
    mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (x - d))]

/-- A canonical shift consuming only a fixed fraction of the radius gap
retains an explicit fraction of the aspect-ratio spreading estimate. -/
theorem shift_spread {ratio α : ℝ} (ha : 0 ≤ α) (hc : α ≤ 1) :
    (1 - α) * (1 - ratio ^ 2) ≤ 1 - (ratio + α * (1 - ratio)) ^ 2 := by
  nlinarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hc)) (sq_nonneg (1 - ratio))]

/-- The canonical-label transfer retains the same 0.015 eV exclusion with
the extra square root of the minimum radius ratio. -/
theorem shifted_thermometer {M pressure moment gross missing : ℝ} (mass : M ≤ 512)
    (line : 0.000085 * (3 + 0.000085 ^ 4) * pressure - 4 * M * 0.000085 ^ 3 ≤
      2 * (1 + 0.000085 ^ 4) * moment)
    (observed : 4.81e11 * moment ≤ gross + missing) (cap : gross + missing ≤ 600) :
    pressure < 0.000015 := by linarith only [mass, line, observed, cap]

/-- Even whole-gate passivity of the total wall return suffices to price
the electron absolute flux against the monitored gross incidence. -/
theorem passive_detector {incoming returned electronAbsolute : ℝ}
    (passive : returned ≤ incoming) (part : electronAbsolute ≤ incoming + returned) :
    electronAbsolute / 2 ≤ incoming := by linarith

/-- A normal electron pressure thermometer at the material can be used
directly, without toroidal symmetry, angular invariants or shellwise isotropy.
Energies are in keV, and 0.0000051 keV equals 0.0051 eV. -/
theorem material_normal_thermometer {M pressure moment heat : ℝ} (mass : M ≤ 512)
    (line : 0.00005 * (3 + 0.00005 ^ 4) * pressure - 4 * M * 0.00005 ^ 3 ≤
      2 * (1 + 0.00005 ^ 4) * moment)
    (trace : (1e20 * 1.602176634e-16 * 299792458 / 2) * moment ≤ heat) (cap : heat ≤ 600) :
    pressure < 0.0000051 := by linarith only [mass, line, trace, cap]

/-- A hot normal stress alone exceeds the gross cap independently of any
correlation between angular direction and energy. -/
theorem material_normal_hot {M pressure moment heat : ℝ} (mass : M ≤ 512)
    (hot : 15 ≤ pressure) (line : 0.0855 * (3 + 0.0855 ^ 4) * pressure -
      4 * M * 0.0855 ^ 3 ≤ 2 * (1 + 0.0855 ^ 4) * moment)
    (trace : (1e20 * 1.602176634e-16 * 299792458 / 2) * moment ≤ heat) :
    3.08e12 < heat := by linarith only [mass, hot, line, trace]

/-- At fixed radius and pitch the first two meridional harmonics suffice
to control incidence for arbitrary higher angular harmonics. -/
theorem angular_minorant (a b : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    (a + b * x) * ((1 + x) / 2) ≤ max (a + b * x) 0 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  by_cases h : 0 ≤ a + b * x
  · rw [max_eq_left h]
    exact mul_le_of_le_one_right h (by linarith)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by linarith)).trans (le_max_right _ _)

end PlasmaLean.Design.ToroidalMomentumExposure
