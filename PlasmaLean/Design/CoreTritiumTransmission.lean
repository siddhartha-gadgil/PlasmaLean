/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferTransmission
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! # Tritium transmission at the protected hot core

The two halves of a stationary transparent cut are priced separately. At a moving
jump the motion-independent bound is for total variation. The finite-layer
test counts only particles resident there at the observation time.
-/

public section
noncomputable section
namespace PlasmaLean.Design.CoreTritiumTransmission

open Set MeasureTheory

/-- The positive energy-coordinate integrals used for the speed and
energy-speed numerators after the substitution x = K / θ. -/
theorem kinetic_quadrature (n : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-t)) = n.factorial := by
  have formula := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1) (by positivity) (by positivity)
  simpa [Real.Gamma_nat_eq_factorial] using formula

/-- In normalized units, the relativistic Kv numerator is at least twice θ
times the speed numerator. The quadratic term in the mass shell is retained. -/
theorem energy_speed_ratio {m θ c : ℝ} (light : 0 < c) :
    2 * θ * (2 * m * θ ^ 2 + 2 * θ ^ 3 / c ^ 2) ≤
      4 * m * θ ^ 3 + 6 * θ ^ 4 / c ^ 2 := by
  field_simp [light.ne']
  nlinarith only [show 0 ≤ θ ^ 4 by positivity]

/-- The hotter matched tritium draws have speed and energy-speed means at
least their launch values. Integrating their gain against the maximal loss
leaves this fraction of each original thermal moment on every gate prefix. -/
theorem retained_moment (t : ℝ) :
    0.975 / 1.09 ≤ Real.exp (-(1.09 * t)) +
      (0.975 / 1.09) * (1 - Real.exp (-(1.09 * t))) := by
  linarith only [Real.exp_pos (-(1.09 * t))]

/-- Positive 15 keV tritium speed numerator with the directed upper
partition correction. Temperature is converted to joules exactly here. -/
theorem launch_speed {m speed : ℝ} (positive : 0 < m) (mass : m ≤ 5.02e-27)
    (thermal : Real.sqrt (8 * (15 * 1.602176634e-16) / (Real.pi * m)) /
      1.00002 ≤ speed) : 1.104e6 < speed := by
  apply lt_of_lt_of_le _ thermal
  apply (lt_div_iff₀ (by norm_num)).mpr
  apply (Real.lt_sqrt (by norm_num)).mpr
  apply (lt_div_iff₀ (mul_pos Real.pi_pos positive)).mpr
  have pm := mul_le_mul Real.pi_lt_d6.le mass positive.le (by norm_num)
  linarith only [pm]

/-- Number and energy crossing from the actual core through one stationary
side of any fixed physical cut. The density-times-speed coefficient is n₀/4. -/
theorem one_way {v number energy : ℝ} (speed : 1.104e6 ≤ v)
    (amount : 5e19 / 4 * (0.975 / 1.09) * v ≤ number)
    (kinetic : 5e19 / 4 * (0.975 / 1.09) * (2 * 15 * 1.602176634e-16) * v ≤ energy) :
    1.23e25 < number ∧ 5.93e10 < energy := by constructor <;> linarith

/-- A radial core with no exterior tritons has at least twice its stationary
one-way cost in the total variation of the moving surface jump. The two
one-sided moving costs are not assumed equal. -/
theorem moving_variation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v weight : X → ℝ) (u : ℝ) (nonnegative : 0 ≤ᵐ[μ] weight)
    (stationary : Integrable (fun x => weight x * |v x|) μ)
    (moving : Integrable (fun x => weight x * (|v x - u| + |-v x - u|) / 2) μ) :
    (∫ x, weight x * |v x| ∂μ) ≤
      ∫ x, weight x * (|v x - u| + |-v x - u|) / 2 ∂μ := by
  apply integral_mono_ae stationary moving
  filter_upwards [nonnegative] with x hx
  have sym := BufferTransmission.antipodal (v := v x) (speed := u)
  linarith only [mul_le_mul_of_nonneg_left sym hx]

/-- A missing tritium trace on just the outward velocities already contradicts
transparent transmission at a stationary sharp interface. -/
theorem no_fuel_free_join {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hot cold normal : X → ℝ) (gate : 1.23e25 ≤ ∫ x, max (normal x) 0 * hot x ∂μ)
    (fuelFree : cold =ᵐ[μ] 0)
    (surface : ∀ᵐ x ∂μ, normal x * (cold x - hot x) = 0) : False := by
  have empty : (fun x => max (normal x) 0 * hot x) =ᵐ[μ] 0 := by
    filter_upwards [fuelFree, surface] with x hc jump
    by_cases sign : normal x ≤ 0
    · simp [max_eq_right sign]
    · have nz : normal x ≠ 0 := (lt_of_not_ge sign).ne'
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp jump).resolve_left nz)
      simp [← eq, hc]
  rw [integral_congr_ae empty] at gate
  simp at gate
  linarith

/-- A rational Gaussian shell probability after bounding the square root and
the denominator. This uses the full 15–30 or 201–210 keV energy cell. -/
theorem launch_bands {low high : ℝ}
    (thermal : (2 / 1.773) * Real.exp (-2) ≤ low)
    (tail : (2 / 1.773) * 3.66 * Real.exp (-14) * (9 / 15) ≤ high) :
    0.152 < low ∧ 2e-6 < high := by
  have exp₂ := pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.719 by linarith [Real.exp_one_lt_d9]) 2
  have exp₁₄ := pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.719 by linarith [Real.exp_one_lt_d9]) 14
  rw [← Real.exp_natCast_mul] at exp₂ exp₁₄
  norm_num at exp₂ exp₁₄
  have lo := one_div_le_one_div_of_le (Real.exp_pos _) exp₂
  have hi := one_div_le_one_div_of_le (Real.exp_pos _) exp₁₄
  rw [Real.exp_neg] at thermal tail
  simp only [one_div] at lo hi
  constructor <;> linarith

/-- Incoming material-clock angular cap and nominal relativistic speed floors
give continuous tagged departure from the hot side, independently of the
buffer's spectrum, loss rate or guide on the far side of the cut. -/
theorem selected_fluxes {F₁ F₂ : ℝ}
    (first : 5e19 * 0.31 * 0.152 * 0.09 * 9.7e5 ≤ F₁)
    (second : 5e19 * 0.974 * 2e-6 * 0.09 * 3.57e6 ≤ F₂) :
    2e23 < F₁ ∧ 3.12e19 < F₂ := by constructor <;> linarith

/-- The improved lower amplitude 0.31 of the original Gaussian is available
on the moderate energy band at all times when θ ≤ 30.1 keV. -/
theorem moderate_floor {ratio : ℝ} (positive : 0 ≤ ratio)
    (root : ratio ^ 2 = (15 / 30.1 : ℝ) ^ 3) :
    0.31 < (0.975 / 1.09) * ratio / 1.00003 := by
  have r : 0.35 < ratio := by
    by_contra! low
    have sq := pow_le_pow_left₀ positive low 2
    linarith
  calc
    (0.31 : ℝ) < (0.975 / 1.09) * (0.35 : ℝ) / 1.00003 := by norm_num
    _ ≤ _ := by gcongr

/-- Resident particles per square metre at any observation time with a
preceding nanosecond of marked departures. Survival includes the removal
channels that apply to that specific energy band. -/
theorem layer_inventory {survive moderate fast : ℝ} (pos : 0 ≤ survive)
    (stock₁ : survive * 1e-9 * (5e19 * 0.31 * 0.152 * 0.09 * 9.7e5) ≤ moderate)
    (stock₂ : survive * 1e-9 * (5e19 * 0.974 * 2e-6 * 0.09 * 3.57e6) ≤ fast) :
    survive * 2e14 ≤ moderate ∧ survive * 3.12e10 ≤ fast := by
  constructor <;> linarith

/-- Every selected flight has positive outward speed until the layer ends.
The deeper high-energy band drives the largest geometric correction. -/
theorem residence_geometry {t turn μ z speed : ℝ}
    (time : t ≤ 1e-9) (rate : turn ≤ 1.67e8 + 2 * 3.7e6)
    (pos : 0 ≤ t) (cone : 0.8 - turn * t ≤ μ)
    (length : z ≤ speed * t) (cap : speed ≤ 3.7e6) :
    0.625 < μ ∧ z ≤ 0.0037 := by
  constructor
  · linarith only [cone, mul_le_mul_of_nonneg_right rate pos, time]
  · exact le_trans length (by nlinarith only [mul_le_mul_of_nonneg_right cap pos, time])

/-- Time integral of the explicit majorant on tritium removal, on any prefix. -/
theorem gain_weight (t κ : ℝ) (remove : 0 < κ) :
    (∫ u in (0 : ℝ)..t, Real.exp (κ * (u - t))) = (1 - Real.exp (-(κ * t))) / κ := by
  have primitive (u : ℝ) : HasDerivAt (fun z => Real.exp (κ * (z - t)) / κ)
      (Real.exp (κ * (u - t))) u := by
    have h := ((((hasDerivAt_id' u).sub_const t).const_mul κ).exp).div_const κ
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => primitive u)
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (κ * (u - t)))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg, sub_div]

/-- For one observation time, the selected curve changes departure measure
into physical phase volume. A measurable, possibly varying survival fraction
can be bounded below before integrating that resident subset. -/
theorem resident_transfer {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (arrive : A → X) (tracked : Measurable arrive)
    (depart : A → ℝ) (gas : X → ℝ) {σ : ℝ}
    (df : Integrable depart μ) (gf : Integrable gas (Measure.map arrive μ))
    (survival : ∀ᵐ a ∂μ, σ * depart a ≤ gas (arrive a)) :
    σ * (∫ a, depart a ∂μ) ≤ ∫ x, gas x ∂Measure.map arrive μ := by
  rw [integral_map tracked.aemeasurable gf.aestronglyMeasurable, ← integral_const_mul]
  exact integral_mono_ae (df.const_mul σ) (gf.comp_measurable tracked) survival

/-- A modest finite collision rate and a large deuteron density still leave
more than 99.8 percent of the moderate cohort unscattered and unfused. -/
theorem example_survival {A : ℝ} (loss : A ≤ (1e6 + 1.8e-21 * 6e22) * 1e-9) :
    0.998 < Real.exp (-A) := by
  linarith only [Real.add_one_le_exp (-A), loss]

end PlasmaLean.Design.CoreTritiumTransmission
