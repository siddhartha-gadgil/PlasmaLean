/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.PressureDrivenRefill
import Mathlib.Tactic

/-! # Variable matched targets on a finite gas-side material layer

The common shell uses only local number density, raw scalar pressure and zero
matched momentum. A variable target contributes this shell on every arrival.
-/

public section
noncomputable section
namespace PlasmaLean.Design.VariableTargetRefill

open Set MeasureTheory

/-- A coarse energy bound first confines the temperature of both D/e targets. -/
theorem temperature_upper {p n U θ : ℝ} (density : 1e22 ≤ n) (warm : 0 ≤ θ)
    (core : p ≤ 955137) (raw : U ≤ 3 * p)
    (target : 3 * n * θ * 1.602176634e-19 ≤ U) : θ < 600 := by
  linarith only [mul_le_mul_of_nonneg_right density warm, core, raw, target]

/-- With both species colder than 600 eV the common Jüttner energy and
partition corrections admit uniform constant factors. -/
theorem thermal_corrections {y : ℝ} (pos : 0 ≤ y) (cool : y ≤ 600 / 510000) :
    1.5 + 75 / 16 * y + 105 / 32 * y ^ 2 < 1.506 ∧
    1 + 15 / 8 * y + 15 / 16 * y ^ 2 < 1.003 := by
  have sq := pow_le_pow_left₀ pos cool 2
  constructor <;> linarith only [cool, sq]

/-- Raw pressure, the preceding thermal energy correction and the upper count
force a positive number-temperature product as well as a temperature floor. -/
theorem temperature_lower {p n U θ : ℝ} (density : n ≤ 6e22) (warm : 0 ≤ θ)
    (core : 480652 ≤ p) (raw : 1.5 * p ≤ U)
    (target : U ≤ 3.012 * n * θ * 1.602176634e-19) :
    1.48e24 ≤ n * θ ∧ 24 ≤ θ := by
  have low := mul_le_mul_of_nonneg_right density warm
  constructor <;> linarith

private def profile (k : ℕ) (x : ℝ) := x ^ (k + 1) * Real.exp (-(8 / 15 * x))

private theorem profile_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (profile k) (x ^ k * Real.exp (-(8 / 15 * x)) *
      ((k + 1 : ℕ) - 8 / 15 * x)) x := by
  have h := (hasDerivAt_pow (k + 1) x).mul (((hasDerivAt_id' x).const_mul (8/15)).neg.exp)
  convert h using 1
  · rfl
  · simp [pow_succ]
    ring

private theorem rising (k : ℕ) {a b : ℝ} (lo : 0 ≤ a)
    (turn : 8 / 15 * b ≤ (k + 1 : ℕ)) : MonotoneOn (profile k) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (profile_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (profile_deriv k x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_deriv k x).deriv]
  have xp := lo.trans hx.1.le
  exact mul_nonneg (by positivity) (by linarith [hx.2])

private theorem falling (k : ℕ) {a b : ℝ} (lo : 0 ≤ a)
    (turn : (k + 1 : ℕ) ≤ 8 / 15 * a) : AntitoneOn (profile k) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x _ => (profile_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (profile_deriv k x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_deriv k x).deriv]
  have xp := lo.trans hx.1.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.1])

private theorem exp_grid {y : ℝ} (n : ℕ) (pos : 0 < (n : ℝ)) (small : y ≤ n) :
    (1 - y / n) ^ n ≤ Real.exp (-y) := by
  have bound : 1 - y / n ≤ Real.exp (-y / n) := by
    have h := Real.add_one_le_exp (-y / n)
    convert h using 1
    ring
  have nonneg : 0 ≤ 1 - y / n := sub_nonneg.mpr ((div_le_one pos).mpr small)
  have powered := pow_le_pow_left₀ nonneg bound n
  rw [← Real.exp_natCast_mul] at powered
  rwa [show (n : ℝ) * (-y / n) = -y by field_simp] at powered

private theorem warm_profile {x : ℝ} (lo : 1 ≤ x) (hi : x ≤ 4) :
    0.57 ≤ profile 2 x := by
  have order := rising 2 (a := 1) (b := 4) (by norm_num) (by norm_num)
    (show (1 : ℝ) ∈ Icc 1 4 by norm_num) ⟨lo, hi⟩ lo
  have e := exp_grid (y := 8 / 15) 16 (by norm_num) (by norm_num)
  norm_num [profile] at order e ⊢
  linarith

private theorem cold_profile {x : ℝ} (lo : 4 ≤ x) (hi : x ≤ 25) :
    0.57 ≤ 0.245 ^ 2 * profile 4 x := by
  by_cases before : x ≤ 75 / 8
  · have order := rising 4 (a := 4) (b := 75 / 8) (by norm_num) (by norm_num)
      (show (4 : ℝ) ∈ Icc 4 (75 / 8) by norm_num) ⟨lo, before⟩ lo
    have e := exp_grid (y := 8 / 15 * 4) 16 (by norm_num) (by norm_num)
    norm_num [profile] at order e ⊢
    linarith
  · have order := falling 4 (a := 75 / 8) (b := 25) (by norm_num) (by norm_num)
      (show x ∈ Icc (75 / 8) 25 from ⟨le_of_not_ge before, hi⟩)
      (show (25 : ℝ) ∈ Icc (75 / 8) 25 by norm_num) hi
    have e := exp_grid (y := 8 / 15 * 25) 256 (by norm_num) (by norm_num)
    norm_num [profile] at order e ⊢
    linarith

/-- Relative to the 600 eV unnormalized Maxwell reference at 10²² per m³,
three quarters of its constant amplitude is present throughout the shell.
The squared input is the ordinary number and Boltzmann comparison. -/
theorem common_amplitude {x s amplitude : ℝ} (lo : 1 ≤ x) (hi : x ≤ 25)
    (count : 1 ≤ s) (product : 0.245 * x ≤ s) (positive : 0 ≤ amplitude)
    (target : s ^ 2 * x ^ 3 * Real.exp (-(8 / 15 * x)) ≤
      (1.003 * amplitude) ^ 2) : 0.75 ≤ amplitude := by
  have xp : 0 ≤ x := by linarith
  have base : 0 ≤ x ^ 3 * Real.exp (-(8 / 15 * x)) := by positivity
  have floor : 0.57 ≤ s ^ 2 * x ^ 3 * Real.exp (-(8 / 15 * x)) := by
    by_cases warm : x ≤ 4
    · have ord := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) count 2) base
      have f := warm_profile lo warm
      dsimp [profile] at f
      linarith only [f, ord]
    · have ord := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) product 2) base
      have f := cold_profile (le_of_not_ge warm) hi
      dsimp [profile] at f
      linarith only [f, ord]
  by_contra! small
  have square := pow_lt_pow_left₀ small positive (by norm_num : 2 ≠ 0)
  nlinarith only [floor, target, square]

/-- Pressure growth and inward pressure supply price true path exposure with
arbitrary time- and space-dependent matched pressure no greater than twice h. -/
theorem variable_gain {now prev supply hmax survival : ℝ} (positive : 0 ≤ 1 - survival)
    (cap : now ≤ hmax) (balance : survival * now ≤ prev + supply) :
    now - prev - supply ≤ hmax * (1 - survival) := by
  nlinarith only [balance, mul_nonneg (sub_nonneg.mpr cap) positive]

/-- Exact finite-delay heat ledger per incidence patch from any identified
radial lower source spectrum. Speeds and endpoint angles may be separate marks. -/
theorem shell_fluence {X : Type*} [MeasurableSpace X] (μ : Measure X) (K hit : X → ℝ)
    {W H L gap heat : ℝ} (energy : Integrable K μ) (measured : Integrable hit μ)
    (positive : 0 < H) (length : 0 ≤ L) (growth : 0 ≤ gap)
    (shell : W ≤ ∫ x, K x ∂μ) (readout : (∫ x, hit x ∂μ) / 4 ≤ heat)
    (clock : ∀ᵐ x ∂μ, (gap * L) * K x ≤ H * hit x) :
    W * gap * L / (4 * H) ≤ heat := by
  have compare := integral_mono_ae (energy.const_mul (gap * L)) (measured.const_mul H) clock
  rw [integral_const_mul, integral_const_mul] at compare
  have bound := mul_le_mul_of_nonneg_left shell (mul_nonneg growth length)
  have wall := mul_le_mul_of_nonneg_left readout positive.le
  apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
  linarith only [compare, bound, wall]

/-- The mass-shell Jacobian on the selected nonrelativistic energy shell
after the angular integral. The coefficient here uses joules per eV. -/
theorem shell_energy {W : ℝ}
    (integral : 0.75 * 0.9998 * 1e22 * 1.602176634e-19 * 4 /
      (5 * Real.sqrt Real.pi) * (160 ^ 2 * Real.sqrt 160 - 20 ^ 2 * Real.sqrt 20) /
      (600 * Real.sqrt 600) ≤ W) : 11850 < W := by
  have root160 : (12.649 : ℝ) ≤ Real.sqrt 160 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have root20 : Real.sqrt 20 ≤ 4.473 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have root600 : Real.sqrt 600 ≤ 24.495 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have rootpi : Real.sqrt Real.pi ≤ 1.773 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_d6]⟩
  have num : 11850 * (600 * (24.495 : ℝ)) * (5 * 1.773) <
      0.75 * 0.9998 * 1e22 * 1.602176634e-19 * 4 *
        (160 ^ 2 * Real.sqrt 160 - 20 ^ 2 * Real.sqrt 20) := by
    linarith only [root160, root20]
  have den := mul_le_mul_of_nonneg_right rootpi (mul_nonneg (show 0 ≤ Real.sqrt 600 by positivity)
    (by norm_num : (0 : ℝ) ≤ 11850 * 600 * 5))
  have scale := mul_le_mul_of_nonneg_right root600 (by norm_num : (0 : ℝ) ≤ 11850 * 600 * 5 * 1.773)
  apply lt_of_lt_of_le _ integral
  apply (lt_div_iff₀ (by positivity : 0 < 600 * Real.sqrt 600)).mpr
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by positivity : 0 < 5 * Real.sqrt Real.pi)).mpr
  linarith only [num, den, scale]

/-- A unit-per-second lower rate on a short path yields essentially the full
first-order optical depth. No upper rate or target regularity is used. -/
theorem unit_gain {d A : ℝ} (short : d ≤ 1e-6) (delay : 0 ≤ d) (rate : d ≤ A) :
    0.999 * d ≤ 1 - Real.exp (-A) := by
  have e := Real.add_one_le_exp d
  have ep := Real.exp_pos d
  have linear : 0.999 * d ≤ d / (1 + d) := by
    apply (le_div_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg delay (sub_nonneg.mpr short)]
  have inv : 1 / Real.exp d ≤ 1 / (1 + d) :=
    one_div_le_one_div_of_le (by linarith) (by linarith only [e])
  have small := Real.exp_le_exp.mpr (neg_le_neg rate)
  rw [Real.exp_neg d] at small
  have complement : 1 - 1 / (1 + d) = d / (1 + d) := by field_simp; ring
  simp only [one_div] at inv complement
  linarith only [linear, complement, inv, small]

/-- A 21 cm region at unit minimum rate exceeds peak and integrated caps. -/
theorem unit_heat {heat : ℝ} (dose : 0.999 * 0.21 * 11850 / 4 ≤ heat) : 621 < heat ∧
    932 < (1.5 - 1e-7) * heat := by constructor <;> linarith

/-- Necessary import under the 1.9 m tracking test, in pascals integrated
inward pressure supply per unit control volume. -/
theorem import_required {C heat : ℝ} (cap : heat ≤ 900)
    (bound : 11850 * (159335 - C) * 1.9 / (4 * 955137) ≤ heat) : 6614 < C := by linarith

/-- Reject the nominal operating point directly on its actual material history. -/
theorem no_operating_pulse {V : NNReal} {h : Contract.PulseHistory 1.5} {heat : ℝ}
    (dose : 11850 * 159335 * 1.9 / (4 * 955137) ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have cap := met.wall_energy_interval (a := 0) (b := 1.5)
    le_rfl (by norm_num) (by change (1.5 : ℝ) ≤ 1.5; rfl) meas
  change (∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t) ≤ (1.5 - 0) * 600 at cap
  linarith only [dose, readout, cap]

/-- Electron masses in kg and rest energies in eV, with E the usual quadratic
momentum energy in eV. The selected shell has a finite flight time. -/
theorem shell_kinematics {m E gamma K v : ℝ} (selected : E ∈ Icc 20 160)
    (mass : m ≤ 9.11e-31) (rest : gamma ^ 2 ≤ 1 + 2 * E / 510000)
    (positive : 1 ≤ gamma) (kinetic : K * (gamma + 1) = 2 * E)
    (speed : 0 ≤ v) (velocity : m * (v * gamma) ^ 2 = 2 * E * 1.602176634e-19) :
    0.9998 * E < K ∧ 2.6e6 < v := by
  have gc : gamma < 1.00032 := by
    by_contra! large
    have sq := pow_le_pow_left₀ (by norm_num) large 2
    linarith only [selected.2, rest, sq]
  constructor
  · have enough := mul_lt_mul_of_pos_left gc (show 0 < 0.9998 * E by linarith [selected.1])
    apply lt_of_mul_lt_mul_right (a := gamma + 1) _ (by linarith)
    linarith only [enough, selected.1, kinetic]
  · by_contra! slow
    have pair := mul_le_mul slow gc.le (by linarith) (by norm_num)
    have nonneg := mul_nonneg speed (show 0 ≤ gamma by linarith)
    have sq := pow_le_pow_left₀ nonneg pair 2
    have mmax := mul_le_mul_of_nonneg_right mass (sq_nonneg (v * gamma))
    linarith only [selected.1, velocity, mmax, sq]

/-- Apply the sliding time window for each incoming speed, keeping the actual
spatially variable collision clock. Native composition with the gross-peak gate. -/
theorem no_operating_of_clocks {V : NNReal} {history : Contract.PulseHistory 1.5}
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : ℝ → ℝ) (hc : Continuous h)
    (K v d hit : X → ℝ) (gain : X → ℝ → ℝ) (heat : ℝ)
    (flight : ∀ x, 0 ≤ K x ∧ 0 ≤ v x ∧ 0 ≤ d x ∧ d x ≤ 4e-6 ∧ v x * d x = 1.9)
    (first : ∀ t ∈ Icc (0 : ℝ) 4e-6, h t ≤ 480665)
    (last : ∀ t ∈ Icc (1.5 - 4e-6 : ℝ) 1.5, 640000 ≤ h t)
    (upper : ∀ t ∈ Icc (0 : ℝ) 1.5, h t ≤ 955137)
    (finite : ∀ x, IntervalIntegrable (gain x) volume (d x) 1.5)
    (clock : ∀ x t, t ∈ Icc (d x) 1.5 → 0 ≤ gain x t ∧
      (1 - gain x t) * h t ≤ h (t - d x))
    (arrivals : ∀ᵐ x ∂μ, K x * v x * (∫ t in (d x)..1.5, gain x t) ≤ hit x)
    (energy : Integrable K μ) (hits : Integrable hit μ) (stored : 11850 ≤ ∫ x, K x ∂μ)
    (incident : (∫ x, hit x ∂μ) / 4 ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, history.wallHeatFlux t)
    (meas : IntervalIntegrable history.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  apply no_operating_pulse (heat := heat) _ readout meas
  apply shell_fluence μ K hit energy hits (by norm_num) (by norm_num) (by norm_num)
    stored incident
  filter_upwards [arrivals] with x arr
  obtain ⟨cost, speed, delay, window, travel⟩ := flight x
  have early t (ht : t ∈ Icc 0 (d x)) := first t ⟨ht.1, ht.2.trans window⟩
  have late t (ht : t ∈ Icc (1.5 - d x) 1.5) :=
    last t ⟨by linarith only [ht.1, window], ht.2⟩
  have exposure t (ht : t ∈ Icc (d x) 1.5) :
      h t - h (t - d x) ≤ (1910274 / 2) * gain x t := by
    obtain ⟨gp, cmp⟩ := clock x t ht
    have cap := upper t ⟨delay.trans ht.1, ht.2⟩
    have opt := variable_gain (now := h t) (prev := h (t - d x)) (supply := 0)
      (survival := 1 - gain x t) (by linarith) cap (by simpa using cmp)
    linarith only [opt]
  have per := PressureDrivenRefill.speed_window h (gain x) hc (by linarith only [window])
    delay speed travel early late (finite x) exposure
  have weighted := mul_le_mul_of_nonneg_left per cost
  linarith only [weighted, arr]

end PlasmaLean.Design.VariableTargetRefill
