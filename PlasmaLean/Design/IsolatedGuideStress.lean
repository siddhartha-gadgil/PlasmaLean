/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MarkedMagnetCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Stress support and proper width of a loaded toroidal installation

The SI torical width criterion is the conditional use of
Hirsch--Kazaras--Khuri--Zhang, Theorem 1.5, on three-dimensional Einstein
initial data. The Euclidean code does not solve those constraints. The
separate Laue and linearized Green-function tests apply to isolated sources.
-/

public section
namespace PlasmaLean.Design.IsolatedGuideStress

open MeasureTheory Set
open scoped Interval

/-- A massive particle's energy minus one third of its pressure trace
in the isotropic rest frame bounds its rest energy. All inputs are energies. -/
theorem particle_energy_minus_pressure {E M : ℝ} (hE : 0 < E)
    (h : M ≤ E) : M ≤ E - (E - M ^ 2 / E) / 3 := by
  have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * E - M by linarith)
  field_simp [hE]
  nlinarith only [hprod]

/-- Energy minus momentum magnitude in an arbitrarily boosted slice of an
isotropic gas. The measured defect is at least half the rest density. -/
theorem boosted_defect {e p rest β : ℝ} (hrest : rest ≤ e - p) (hep : 0 ≤ e + p)
    (hb : 0 ≤ β) (hv : β < 1) : rest / 2 ≤ (e + p) / (1 + β) - p := by
  have h := div_le_div_of_nonneg_left hep (show 0 < 1 + β by positivity)
    (show 1 + β ≤ 2 by linarith)
  linarith

/-- Adding an independent sector satisfying the dominant energy condition
preserves a lower bound on the energy--momentum defect. -/
theorem additional_matter {X : Type*} [SeminormedAddCommGroup X] (j k : X)
    {u v floor : ℝ} (hf : floor ≤ u - ‖j‖) (hDEC : ‖k‖ ≤ v) :
    floor ≤ u + v - ‖j + k‖ := by linarith [norm_add_le j k]

/-- For a torical band in admissible, horizon-free Einstein initial data,
the contraposition of the geometric radius criterion gives a directly
measurable SI bound. `ρ` is a mass-equivalent lower bound on the local
energy--momentum defect, and `w` is the proper width of the band. -/
theorem torical_width {G c ρ w : ℝ} (hc : 0 < c)
    (h : (8 * Real.pi * G * ρ / c ^ 2) * w ^ 2 < 3 * Real.pi ^ 2 / 2) :
    16 * G * ρ * w ^ 2 < 3 * Real.pi * c ^ 2 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hc)] at h
  apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp
  linarith only [h]

/-- Propagate one-sided measured lower bounds on band width, density and
Newton's constant to an excluded scale. -/
theorem excluded_width {G G₀ ρ ρ₀ w w₀ c : ℝ} (hG : 0 ≤ G₀) (hg : G₀ ≤ G)
    (hr : 0 ≤ ρ₀) (hd : ρ₀ ≤ ρ) (hw : 0 ≤ w₀) (hb : w₀ ≤ w)
    (hlimit : 16 * G * ρ * w ^ 2 < 3 * Real.pi * c ^ 2) :
    16 * G₀ * ρ₀ * w₀ ^ 2 < 3 * Real.pi * c ^ 2 := by
  have h₁ := mul_le_mul hg hd hr (hG.trans hg)
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ hw hb 2) (sq_nonneg _)
    (mul_nonneg (hG.trans hg) (hr.trans hd))
  linarith only [h₂, hlimit]

/-- Numerical corollary for the cold torical collar of the isobaric launch.
The argument is the actual dilation times its proper length comparison. -/
theorem dense_collar_scale {scale : ℝ}
    (h : 16 * 6.67e-11 * (1.5e22 * 3.34e-27) * (0.249 * scale) ^ 2 <
      3 * Real.pi * 299792458 ^ 2) : scale < 1.61e16 := by
  by_contra! hs
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.61e16) hs 2
  nlinarith only [Real.pi_lt_d4, hsq, h]

/-- The hot fuel by itself has a finite proper width ceiling on both launches. -/
theorem hot_collar_scale {scale : ℝ}
    (h : 16 * 6.67e-11 * (5e19 * (3.34e-27 + 5e-27)) * (0.698 * scale) ^ 2 <
      3 * Real.pi * 299792458 ^ 2) : scale < 6.3e16 := by
  by_contra! hs
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.3e16) hs 2
  nlinarith only [Real.pi_lt_d4, hsq, h]

/-- The sum of electromagnetic energy and vertical momentum flux counts
only horizontal field components, including the full toroidal component. -/
theorem electromagnetic_vertical (ε ν Ex Ey Ez Bx By Bz : ℝ) :
    let u := (ε * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) + ν * (Bx ^ 2 + By ^ 2 + Bz ^ 2)) / 2
    u + (u - ε * Ez ^ 2 - ν * Bz ^ 2) = ε * (Ex ^ 2 + Ey ^ 2) + ν * (Bx ^ 2 + By ^ 2) := by
  dsimp
  ring

/-- The two opposite vertical null inequalities suffice on the unmeasured
sector, even when it has nonzero Poynting flux. -/
theorem vertical_null {u s k : ℝ} (hp : 0 ≤ u + s + 2 * k) (hm : 0 ≤ u + s - 2 * k) :
    0 ≤ u + s := by linarith

/-- Total energy pays the directional flux floor at rest or at a Laue
return. An identified positive kinetic stock can be subtracted separately. -/
theorem isolated_inventory {X : Type*} [MeasurableSpace X] (m : Measure X)
    (energy stress bore : X → ℝ) (hu : Integrable energy m) (hs : Integrable stress m)
    (hb : Integrable bore m) (h : ∀ᵐ x ∂m, bore x ≤ energy x + stress x)
    (hlaue : ∫ x, stress x ∂m = 0) : (∫ x, bore x ∂m) ≤ ∫ x, energy x ∂m := by
  have hu' := integral_mono_ae hb (hu.add hs) h
  simpa [Pi.add_def, integral_add hu hs, hlaue] using hu'

/-- For a short pulse retain the endpoint virial, bounded by measured
energy-weighted vertical lengths at the two endpoints. -/
theorem finite_pulse {T c E Z₀ Z₁ G₀ G₁ budget : ℝ} (hc : 0 < c)
    (h : budget ≤ T * E + G₁ - G₀) (h₀ : -Z₀ ≤ c * G₀) (h₁ : c * G₁ ≤ Z₁) :
    c * budget ≤ c * T * E + Z₀ + Z₁ := by
  linarith only [mul_le_mul_of_nonneg_left h hc.le, h₀, h₁]

/-- Positive field energy excludes a stationary isolated apparatus whose
other constituents have nonnegative integrated spatial stress trace. -/
theorem isolated_tension {field matter : ℝ} (hf : 0 < field)
    (h : field + matter = 0) : matter < 0 := by linarith

/-- Integral of the reciprocal chord upper envelope on half the center ring.
The logarithm comes from the aspect ratio and applies to nonuniform fields. -/
theorem chord_envelope {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∫ t in (0:ℝ)..Real.pi, 1 / (a + R * t)) = Real.log (1 + Real.pi * R / a) / R := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) Real.pi) : 0 < a + R * x := by
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hR.le hx.1)
  have hcont : ContinuousOn (fun x : ℝ => 1 / (a + R * x)) (uIcc 0 Real.pi) :=
    continuousOn_const.div (by fun_prop) (fun x hx => (hd x hx).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Real.log (a + R * x) / R)
    (f' := fun x : ℝ => 1 / (a + R * x)) (a := 0) (b := Real.pi)
    (fun x hx => by
      have hlin : HasDerivAt (fun t : ℝ => a + R * t) (0 + R * 1) x :=
        (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul R)
      convert (hlin.log (hd x hx).ne').div_const R using 1
      field_simp [hR.ne', (hd x hx).ne']
      ring)
    hcont.intervalIntegrable
  rw [hint, ← sub_div]
  simp only [mul_zero, add_zero]
  rw [← Real.log_div (hd Real.pi (right_mem_uIcc : Real.pi ∈ uIcc 0 Real.pi)).ne' ha.ne']
  congr 2
  field_simp

/-- Integrating the center-circle averaged Green kernel against any
nonnegative source preserves the derived logarithmic floor. -/
theorem ring_source {X : Type*} [MeasurableSpace X] (m : Measure X)
    (source kernel : X → ℝ) {floor inventory : ℝ} (hf : 0 ≤ floor)
    (hs : Integrable source m) (hi : Integrable (fun x => kernel x * source x) m)
    (hpos : ∀ᵐ x ∂m, 0 ≤ source x) (hk : ∀ᵐ x ∂m, floor ≤ kernel x)
    (hinv : inventory ≤ ∫ x, source x ∂m) :
    floor * inventory ≤ ∫ x, kernel x * source x ∂m := by
  calc
    floor * inventory ≤ floor * (∫ x, source x ∂m) := mul_le_mul_of_nonneg_left hinv hf
    _ = ∫ x, floor * source x ∂m := (integral_const_mul ..).symm
    _ ≤ _ := integral_mono_ae (hs.const_mul _) hi (by
      filter_upwards [hpos, hk] with x hx hy using mul_le_mul_of_nonneg_right hy hx)

/-- A conservative logarithmic enhancement at the documented repeat floor. -/
theorem repeat_log {ratio : ℝ} (h : (2 : ℝ) ^ 45 / 1.00034 ≤ ratio) :
    31 < Real.log (1 + Real.pi * ratio) := by
  have hr : 0 ≤ ratio := le_trans (by norm_num) h
  apply (Real.lt_log_iff_exp_lt (show 0 < 1 + Real.pi * ratio by positivity)).mpr
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 31
  have hm := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hr
  have hid : Real.exp (31 : ℝ) = Real.exp 1 ^ 31 := by simp
  rw [hid]
  linarith only [hp, hm, h]

end PlasmaLean.Design.IsolatedGuideStress
