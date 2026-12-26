/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DriftingThermalWall

/-!
# Drifting electrons with only averaged edge thermometry

N-361 bounds the electron inventory on the high-drift portion of a wall
aperture and the pressure on the complementary portion. A supporting
affine inequality for Pauli-limited radial spectra combines the two tests.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ThermalWallMixtures
open MeasureTheory

/-- On the fast portion a minimum bulk speed follows directly from the
Lorentz factor. Here b is the squared electron bulk speed divided by c². -/
theorem fast_speed {γ b : ℝ} (fast : 1.001 < γ) (shell : γ ^ 2 * (1 - b) = 1) :
    0.00199 < b := by
  by_contra! low
  have gs : (1.001 : ℝ) ^ 2 < γ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr fast) (by linarith : 0 < γ + 1.001)]
  nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.mpr low)]

/-- Charge-weighted ion velocity control then makes the fast electron
number negligible in 100 eV pressure units. -/
theorem fast_inventory {p n b : ℝ} (hn : 0 ≤ n) (fast : 0.00199 ≤ b)
    (ion : 3.3e-27 * n * 299792458 ^ 2 * b ≤ 3 * p) :
    1.602176634e-17 * n ≤ 0.0001 * p := by
  nlinarith [mul_le_mul_of_nonneg_left fast hn]

/-- On a slow portion the raw electronic pressure is mostly proper
normal stress. No temperature of the electrons is assumed here. -/
theorem slow_pressure {p pe peRest pi γ : ℝ} (hr : 0 ≤ peRest) (hi : 0 ≤ pi)
    (hγ : 1 ≤ γ) (slow : γ ≤ 1.001) (ht : pi ≤ p)
    (boost : pe ≤ (1 + 4 / 3 * (γ ^ 2 - 1)) * peRest + γ * 0.00028 * pi) :
    pe ≤ 1.004 * peRest + 0.0003 * p := by
  have gs : γ ^ 2 ≤ 1.001 ^ 2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr slow
  have c : 1 + 4 / 3 * (γ ^ 2 - 1) ≤ (1.004 : ℝ) := by linarith
  have d : γ * 0.00028 ≤ (0.0003 : ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_right c hr, mul_le_mul_of_nonneg_right d hi]

/-- The supporting line for a filled ball applies at every density,
including below that ball's number, and survives subaperture averaging. -/
theorem radial_support {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f ball cost : X → ℝ) (cut : ℝ)
    (hf : Integrable f μ) (hb : Integrable ball μ)
    (hcf : Integrable (fun x => cost x * f x) μ)
    (hcb : Integrable (fun x => cost x * ball x) μ)
    (sign : ∀ᵐ x ∂μ, 0 ≤ (cost x - cut) * (f x - ball x)) :
    (∫ x, cost x * ball x ∂μ) + cut * ((∫ x, f x ∂μ) - ∫ x, ball x ∂μ)
      ≤ ∫ x, cost x * f x ∂μ := by
  have point : ∀ᵐ x ∂μ, cost x * ball x - cut * ball x ≤ cost x * f x - cut * f x :=
    sign.mono fun x hx => by linarith
  have h := integral_mono_ae (hcb.sub (hb.const_mul cut)) (hcf.sub (hf.const_mul cut)) point
  simp only [Pi.sub_apply, integral_sub hcb (hb.const_mul cut),
    integral_sub hcf (hf.const_mul cut), integral_const_mul] at h
  linarith

/-- Conservative supporting line parameters at R = mₑ · 10650 m/s. -/
theorem radial_constants :
    (1.375e-19 : ℝ) < 9.109e-31 * 10650 ^ 3 / (4 * 1.000001 * 2.000001) ∧
    9.11e-31 * 10650 ^ 3 / 8 * 2.64e22 - 1800 < (1832 : ℝ) := by norm_num

/-- Pointwise support integrated with the actual measure of a subaperture.
The restricted measure need not be normalized. -/
theorem integrate_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n Q : X → ℝ)
    (hn : Integrable n μ) (hQ : Integrable Q μ)
    (point : ∀ᵐ x ∂μ, 1.375e-19 * n x - 1832 ≤ Q x) :
    1.375e-19 * (∫ x, n x ∂μ) - 1832 * μ.real Set.univ ≤ ∫ x, Q x ∂μ := by
  have hk : Integrable (fun _ : X => (1832 : ℝ)) μ := integrable_const _
  have hr : Integrable (fun x => 1.375e-19 * n x) μ := hn.const_mul _
  have h := integral_mono_ae (hr.sub hk) hQ point
  simp only [Pi.sub_apply] at h
  rw [integral_sub hr hk, integral_const_mul, integral_const] at h
  simpa [Measure.real, mul_comm] using h

/-- The quantities below are true common probability means over wall
position, time, or both. Counts and area of the slow subset are left
unnormalized. D is the mean deficit below the 429 kPa wall floor and
Δ the tolerated mean excess over the ion raw-temperature budget. -/
structure Gate (D Δ : ℝ) where
  pressure : ℝ
  normal : ℝ
  ion : ℝ
  number : ℝ
  slowProper : ℝ
  slowArea : ℝ
  gross : ℝ
  electronTemperature : pressure - ion ≤ 1.602176634e-17 * number
  ionTemperature : ion ≤ 1.602176634e-17 * number + Δ
  normalSupport : 54 * normal - 18 ^ 3 * (0.197 + 6.07e-7 * pressure) ≤ 8 * gross
  fastInventory : 1.602176634e-17 * (number - 1.001 * slowProper) ≤ 0.0001 * pressure
  slowPressure : 429000 * slowArea ≤ ion + 1.004 * normal + 0.0003 * pressure + D
  radialSupport : 1.375e-19 * slowProper - 1832 * slowArea ≤ gross

/-- The exact SI gate constraints force a 920 W/m² lower bound with no
uniform electron drift and no pointwise temperature assumption. -/
theorem mean_incidence (g : Gate 0 0) (hot : 429000 ≤ g.pressure) : 920 < g.gross := by
  linarith only [g.electronTemperature, g.ionTemperature, g.normalSupport,
    g.fastInventory, g.slowPressure, g.radialSupport, hot]

/-- At the 600 cap, a qualifying mean pressure requires a quantitative
violation of the ion-temperature or pointwise pressure-floor readout. -/
theorem gate_defects {D Δ : ℝ} (g : Gate D Δ) (hot : 429000 ≤ g.pressure)
    (cap : g.gross ≤ 600) :
    (D = 0 → 50000 < Δ) ∧ (Δ = 0 → 75000 < D) := by
  constructor <;> intro h <;>
    linarith only [g.electronTemperature, g.ionTemperature, g.normalSupport,
      g.fastInventory, g.slowPressure, g.radialSupport, hot, cap, h]

/-- Even without a separate pressure-mean floor, the mean pointwise
deficit plus mean excess must be appreciable at the operating cap. -/
theorem total_gate_defect {D Δ : ℝ} (g : Gate D Δ) (hD : 0 ≤ D)
    (pressure : 429000 - D ≤ g.pressure) (cap : g.gross ≤ 600) : 49700 < D + Δ := by
  linarith only [g.electronTemperature, g.ionTemperature, g.normalSupport,
    g.fastInventory, g.slowPressure, g.radialSupport, pressure, cap, hD]

end PlasmaLean.Design.ThermalWallMixtures
