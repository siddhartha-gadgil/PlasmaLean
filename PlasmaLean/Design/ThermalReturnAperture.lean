/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WallReturnAveraging

/-! # Bounding the freshly thermalized part of a specular material spectrum

Divide terminal phase points into low energy, a grazing belt, and its complement.
The constants below use one-way power in W/m² and stock in J/m³.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ThermalReturnAperture
open MeasureTheory

/-- A fresh gain is bounded by the physical late density as well as the envelope on
its whole trajectory. The heat term is needed only away from the angular belt. -/
theorem aperture_pointwise {w K v u f g M K₀ v₀ a : ℝ} (weight : 0 ≤ w)
    (energy : w ≤ K) (speed : 0 ≤ v) (pitch : 0 ≤ u) (made : 0 ≤ g)
    (late : g ≤ f) (envelope : g ≤ M) (threshold : 0 ≤ K₀) (vpos : 0 < v₀)
    (apos : 0 < a) (above : K₀ < K → v₀ ≤ v) :
    w * g ≤ K₀ * f + (if u < a then w * M else 0) +
      (v₀ * a)⁻¹ * (K * v * u * f) := by
  have fp := made.trans late
  have kp := weight.trans energy
  have cheap := mul_nonneg threshold fp
  have band : 0 ≤ (if u < a then w * M else 0) := by
    split <;> first | exact mul_nonneg weight (made.trans envelope) | positivity
  have price : 0 ≤ (v₀ * a)⁻¹ * (K * v * u * f) := by positivity
  by_cases lo : K ≤ K₀
  · linarith only [mul_le_mul (energy.trans lo) late made threshold, band, price]
  by_cases angle : u < a
  · rw [ite_eq_left angle]
    linarith only [mul_le_mul_of_nonneg_left envelope weight, cheap, price]
  rw [ite_eq_right angle, add_zero]
  have vg := mul_le_mul (above (lt_of_not_ge lo)) (le_of_not_gt angle) apos.le speed
  have fg := mul_le_mul energy late made kp
  have h := mul_le_mul fg vg (mul_pos vpos apos).le (mul_nonneg kp fp)
  have paid : w * g ≤ (v₀ * a)⁻¹ * (K * v * u * f) := by
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos vpos apos)]
    linarith only [h]
  linarith only [paid, cheap]

/-- Bochner integral form, valid also over a product of momentum, wall position
and terminal observation time. The measure can duplicate a single incoming trace. -/
theorem aperture_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w K v u f g M : X → ℝ) {K₀ v₀ a : ℝ}
    (threshold : 0 ≤ K₀) (vpos : 0 < v₀) (apos : 0 < a)
    (data : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ K x ∧ 0 ≤ v x ∧ 0 ≤ u x ∧
      0 ≤ g x ∧ g x ≤ f x ∧ g x ≤ M x ∧ (K₀ < K x → v₀ ≤ v x))
    (ig : Integrable (fun x => w x * g x) μ) (ic : Integrable f μ)
    (ib : Integrable (fun x => if u x < a then w x * M x else 0) μ)
    (iq : Integrable (fun x => K x * v x * u x * f x) μ) :
    (∫ x, w x * g x ∂μ) ≤ K₀ * (∫ x, f x ∂μ) +
      (∫ x, if u x < a then w x * M x else 0 ∂μ) +
      (v₀ * a)⁻¹ * ∫ x, K x * v x * u x * f x ∂μ := by
  have bound := integral_mono_ae ig (((ic.const_mul K₀).add ib).add
    (iq.const_mul (v₀ * a)⁻¹)) (by
      filter_upwards [data] with x hx
      exact aperture_pointwise hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 threshold vpos apos hx.2.2.2.2.2.2.2)
  change (∫ x, w x * g x ∂μ) ≤ ∫ x, (K₀ * f x + (if u x < a then w x * M x else 0)) +
    (v₀ * a)⁻¹ * (K x * v x * u x * f x) ∂μ at bound
  have hsum : Integrable (fun x => K₀ * f x + (if u x < a then w x * M x else 0)) μ :=
    (ic.const_mul K₀).add ib
  rwa [integral_add hsum (iq.const_mul (v₀ * a)⁻¹),
    integral_add (ic.const_mul K₀) ib, integral_const_mul, integral_const_mul] at bound

/-- The true kinetic-energy Jacobian cancels the factor γ in the moment K/γ. -/
theorem jacobian_cancel {x : ℝ} (pos : 0 ≤ x) :
    ((1 + x) * Real.sqrt (1 + x / 2)) / (1 + x) = Real.sqrt (1 + x / 2) ∧
      Real.sqrt (1 + x / 2) ≤ 1 + x / 4 := by
  constructor
  · field_simp [show 1 + x ≠ 0 by positivity]
  · have sq := Real.sq_sqrt (show 0 ≤ 1 + x / 2 by positivity)
    nlinarith [Real.sqrt_nonneg (1 + x / 2), sq_nonneg x]

/-- The two endpoint gamma-integral tails use one common upper bound on θ;
the middle contribution has length (5/2)(600−24). -/
theorem radial_budget :
    ((15 / 4 : ℝ) * 600 + 1.13 * 0.82 * 2.5 * (600 - 24)) / (4 * 510000) < 0.0018 ∧
    (955137 : ℝ) * (1.5 + 1.13 * 0.82 * 3.22 + 0.0018) < 4.30e6 := by norm_num

/-- At a speed below the cut the kinetic energy is below the indicated threshold,
using K = m γ² v²/(γ+1) and an upper bound on γ² at that speed. -/
theorem speed_prices :
    (70000 : ℝ) ^ 2 < 299792458 ^ 2 * (1 - 1 / 1.000001) ∧
    (9.11e-31 : ℝ) * 1.000001 * 70000 ^ 2 / 2 < 0.016 * 1.602176634e-19 ∧
    (3000 : ℝ) ^ 2 < 299792458 ^ 2 * (1 - 1 / 1.000001) ∧
    (3.344e-27 : ℝ) * 1.000001 * 3000 ^ 2 / 2 < 0.1 * 1.602176634e-19 := by norm_num

/-- The original restricted cold-sphere envelope already gives the peak contradiction. -/
theorem electron_aperture {gain Q : ℝ} (heat : Q ≤ 480)
    (stock : gain ≤ 0.016 * 1.602176634e-19 * 3e22 + 0.00006 * 4.32e6 +
      2 * Q / (70000 * 0.00006)) : gain < 566 := by
  norm_num [div_eq_mul_inv] at stock
  linarith

/-- High terminal stock also forces high incidence independently of when the rate was paid. -/
theorem electron_fluence {gain Q : ℝ} (fresh : 233000 < gain)
    (stock : gain ≤ 0.016 * 1.602176634e-19 * 3e22 + 0.00006 * 4.32e6 +
      2 * Q / (70000 * 0.00006)) : 488000 < Q ∧ 1950 < 0.004 * Q := by
  norm_num [div_eq_mul_inv] at stock
  constructor <;> linarith

/-- The chosen four-millisecond windows sit inside the same finite operating gate. -/
theorem wide_pressure_windows :
    (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 * (90.001 + 3562 * 0.0341 * 0.005) < 484000 ∧
    639900 < (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 *
      (90 + 19.35 * 1.495 + 0.4 * 1.495 ^ 2) ∧
    (0.004 : ℝ) / (0.004 - 7.34e-12) < 1.000004 := by norm_num

/-- The core pressure windows, monotone high complement and the return multiplicity
leave room for a finite-dilation transfer error of 800 J/m³. -/
theorem wide_gain_floor {early late gain u pe pl : ℝ} (initial : pe ≤ 484000 / 2)
    (terminal : 639900 / 2 ≤ pl) (energy : 149.8 * (3e22 * 1.602176634e-19) ≤ u)
    (earlyCap : early ≤ 3 * pe - u) (rise : 3 * (pl - pe) ≤ late - early)
    (returns : late ≤ 1.000004 * early + gain + 800) : 233000 < gain := by linarith

/-- Both species use the all-energy radial upper envelope. -/
theorem mixture_aperture {gain Q : ℝ} (heat : Q ≤ 600)
    (stock : gain ≤ 0.1 * 1.602176634e-19 * 12e22 + 0.0001 * 8.60e6 +
      2 * Q / (3000 * 0.0001)) : gain < 6783 := by
  norm_num [div_eq_mul_inv] at stock
  linarith

/-- Total-pressure readouts alone force an increase of the wall kinetic-energy stock
when the counted returning gain satisfies the thermal aperture bound. -/
theorem stock_change_four {gain change : ℝ} (price : 117506 - 1.25 * change ≤ gain)
    (fresh : gain < 6783) : 88570 < change := by linarith

theorem stock_change_eleven {gain change : ℝ} (price : 346900 - (12 / 11) * change ≤ gain)
    (fresh : gain < 6783) : 311750 < change := by linarith

end PlasmaLean.Design.ThermalReturnAperture
