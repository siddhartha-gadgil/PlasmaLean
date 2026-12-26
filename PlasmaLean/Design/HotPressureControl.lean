/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ControlledPressureTransition
public import PlasmaLean.Theory.Contract.FinitePulse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Homogeneous hot fuel with a controlled pressure and a singular ignition clock -/

public section
namespace PlasmaLean.Design.HotPressureControl

open Set MeasureTheory

/-- A small heavy-ion temperature-to-rest-energy ratio bounds the
difference of the three thermal energies lost or gained per birth. -/
theorem thermal_count_term {θ uD uT uA : ℝ}
    (d : uD ≤ 1.5002 * θ) (t : uT ≤ 1.5002 * θ) (a : 1.5 * θ ≤ uA)
    (positive : 0 ≤ θ) : uD + uT - uA ≤ 1.51 * θ := by linarith

/-- The two electrons supply at least half the charged-particle heat
capacity weight everywhere on the nominal gate. -/
theorem capacity_floor {N c C : ℝ} (charged : N ≤ 4) (positive : 0 < N)
    (ions : 2 * 1.531 + (N - 2) * 1.5 ≤ c) (average : N * C = c) :
    1.515 < C := by
  by_contra! small
  have upper := mul_le_mul_of_nonneg_left small positive.le
  linarith only [upper, average, ions, charged]

/-- Uniform gap between effective pressure produced directly in a birth
and the pressure increase due to its energy-matched thermal target. -/
theorem event_gap {A g θ c R M : ℝ} (released : 3020 ≤ A) (pos : 0 ≤ θ)
    (capacity : 1.515 ≤ c) (count : g ≤ 1.51 * θ)
    (target : c * (M + θ) = A + g) (raw : (2 / 3 : ℝ) * (A - 6.1) ≤ R) :
    M + 15.8 < R := by
  by_contra! small
  have nonneg : 0 ≤ M + θ := by linarith
  have upper := mul_le_mul_of_nonneg_right capacity nonneg
  linarith only [upper, target, count, raw, released, pos, small]

/-- Integrating the nominal unit-rate equation yields a negative
pressure response at every positive time, including the late gate. -/
theorem nominal_gap {D slope : ℝ → ℝ} {T k : ℝ} (gate : 0 ≤ T) (start : D 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt D (slope t) t)
    (bound : ∀ t ∈ Icc 0 T, slope t + D t ≤ -k) :
    D T ≤ -k * (1 - Real.exp (-T)) := by
  let F := fun t => Real.exp t * (D t + k)
  let F' := fun t => Real.exp t * (D t + k) + Real.exp t * slope t
  have deriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt F (F' t) t := by
    convert (Real.hasDerivAt_exp t).mul ((hd t ht).add_const k) using 1
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => show F' t ≤ 0 from by
      have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
        (show D t + k + slope t ≤ 0 by linarith [bound t (interior_subset ht)])
      linarith only [h])
  have endpoint := mono (show 0 ∈ Icc 0 T from ⟨le_rfl, gate⟩)
    (show T ∈ Icc 0 T from ⟨gate, le_rfl⟩) gate
  simp only [F, start, Real.exp_zero, one_mul, zero_add] at endpoint
  have divide := mul_le_mul_of_nonneg_left endpoint (Real.exp_pos (-T)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at divide
  linarith

theorem physical_gap : 740 < (15.8 : ℝ) * 0.0059 * 5e19 * 1.602176634e-16 := by norm_num

/-- The reciprocal changes preserve the full product of the two
incident distributions at launch. The fuel inventory difference
persists through any common charged birth count. -/
theorem reciprocal_loading {a d t b : ℝ} (positive : 0 < a) :
    (a * d) * (a⁻¹ * t) = d * t ∧ (a - b) - (a⁻¹ - b) = a - a⁻¹ := by
  constructor
  · field_simp
  · ring

/-- At the singular origin the rate is fixed, provided this actual
pressure-clock and reaction-sensitivity denominator is nonzero. -/
theorem initial_rate {h₂ rq c rg ν : ℝ} (regular : c + rg ≠ 0) :
    h₂ - rq - ν * (c + rg) = 0 ↔ ν = (h₂ - rq) / (c + rg) := by
  rw [eq_div_iff regular]
  constructor <;> intro h <;> linarith

/-- Coefficients of the regular-singular integration operator are
1/(β+n), verified for every analytic degree including the constant. -/
theorem resolvent_moment {β : ℝ} (positive : 0 < β) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ (β + n - 1)) = 1 / (β + n) := by
  have pos : 0 < β + n := by positivity
  rw [integral_rpow (Or.inl (by linarith : -1 < β + n - 1))]
  simp [sub_add_cancel, Real.zero_rpow pos.ne']

/-- The two constraint residuals have zero derivative in the
auxiliary coordinate, including before tracking has been established. -/
theorem clock_identities {c PMq h₁ h₂ rq rg ν z νz : ℝ}
    (nonzero : c ≠ 0) (clock : c = PMq - h₁)
    (equation : c * (z * νz) = h₂ - rq - ν * (c + rg)) :
    (PMq - h₁) / c - 1 = 0 ∧ (h₂ - rq - ν * rg) / c - ν - z * νz = 0 := by
  constructor
  · rw [← clock, div_self nonzero, sub_self]
  · field_simp
    linarith only [equation]

/-- When both clock identities hold, the deviation of the real
pressure from its prescribed value satisfies a homogeneous loss law. -/
theorem error_equation {p h P R h' ν z : ℝ} (target : P - h = z)
    (source : h' - R = z * ν) : R + ν * (P - p) - h' = -ν * (p - h) := by
  rw [← target] at source
  linarith only [source]

/-- The integrating factor with the actual cumulative collision rate
forces the pressure error to remain identically zero on the gate. -/
theorem zero_tracking_error {e dose ν : ℝ → ℝ} {a b : ℝ} (initial : e a = 0)
    (rate : ∀ t ∈ uIcc a b, HasDerivAt dose (ν t) t)
    (loss : ∀ t ∈ uIcc a b, HasDerivAt e (-ν t * e t) t) : e b = 0 := by
  have deriv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t => Real.exp (dose t) * e t) 0 t := by
    convert (rate t ht).exp.mul (loss t ht) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, initial, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne'

/-- The one-way wall power of an isotropic momentum law has kernel
`K |v| / 4`. Its continuity only needs the energy-weighted density difference. -/
theorem radial_power_continuity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℝ) (K v f g : X → ℝ)
    (hf : Integrable (fun x => (K x * v x / 4) * f x) μ)
    (hg : Integrable (fun x => (K x * v x / 4) * g x) μ)
    (hW : Integrable (fun x => K x * |g x - f x|) μ)
    (phys : ∀ᵐ x ∂μ, 0 ≤ K x ∧ 0 ≤ v x ∧ v x ≤ c) :
    |(∫ x, (K x * v x / 4) * g x ∂μ) - ∫ x, (K x * v x / 4) * f x ∂μ| ≤
      (c / 4) * ∫ x, K x * |g x - f x| ∂μ := by
  rw [← integral_sub hg hf, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hg.sub hf).abs (hW.const_mul (c / 4))
  filter_upwards [phys] with x hx
  change |(K x * v x / 4) * g x - (K x * v x / 4) * f x| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hx.1 hx.2.1) (by norm_num))]
  have bound := mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg hx.1 (abs_nonneg (g x - f x)))
  linarith only [bound]

/-- The nominal N429 triton floor persists under a uniform error in the
triton reading; any charged material readout includes its incidence. -/
theorem wall_power_floor {nominal tritons charged : ℝ} (start : 5.93e10 < nominal)
    (error : |tritons - nominal| ≤ 3e8) (included : tritons ≤ charged) :
    5.90e10 < charged := by
  linarith only [start, (abs_le.mp error).1, included]

/-- Even a space-time mean ceiling of 600 W/m² fails for this spatially
constant 1.5-second trace. -/
theorem wall_fluence {q : ℝ → ℝ} (finite : IntervalIntegrable q volume 0 1.5)
    (floor : ∀ t ∈ Icc 0 1.5, 5.90e10 ≤ q t) :
    8.85e10 ≤ ∫ t in (0 : ℝ)..1.5, q t := by
  have lower := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1.5)
    (intervalIntegrable_const (c := (5.90e10 : ℝ))) finite floor
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    show (1.5 : ℝ) * 5.90e10 = 8.85e10 by norm_num] using lower

/-- Material incidence directly excludes every native output goal. -/
theorem no_hot_wall_pulse {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {t : ℝ} (time : t ∈ Icc 0 s.duration) (cap : (s.wallFluxLimit : ℝ) ≤ 600)
    (hot : 5.90e10 ≤ h.wallHeatFlux t) : ¬ Contract.FinitePulsePerformance s h := by
  intro yes
  have upper := (yes.maintained.2.wall t time).2.2.trans cap
  linarith

/-- At fixed pressure the reciprocal pure fuel perturbation consumes
extra ion pressure and strictly lowers the electron thermometer. -/
theorem electron_temperature_loss {a : ℝ} (pos : 0 < a) (changed : a ≠ 1) :
    60 / (a + a⁻¹) - 15 < 15 := by
  have sq := sq_pos_of_ne_zero (sub_ne_zero.mpr changed)
  have above : 2 < a + a⁻¹ := by
    apply lt_of_mul_lt_mul_right (a := a) (by
      rw [add_mul, inv_mul_cancel₀ pos.ne']
      nlinarith only [sq]) pos.le
  have div : 60 / (a + a⁻¹) < 30 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  linarith

/-- Independent native failure at a selected hot core cut for each
nontrivial pure reciprocal preparation, even with a different material edge. -/
theorem no_pulse_of_electron_floor {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {a r : ℝ} (pos : 0 < a) (changed : a ≠ 1) (cut : r ∈ Icc (0 : ℝ) s.coreRadius.val)
    (gate : (0 : ℝ) ∈ Icc 0 s.duration)
    (required : 15 ≤ (s.temperatureFloor .electron r 0 : ℝ))
    (reading : ((h.volume r).species .electron).temperature 0 = 60 / (a + a⁻¹) - 15) :
    ¬ Contract.FinitePulsePerformance s h := by
  intro yes
  have lower := (yes.maintained.2.core r cut 0 gate .electron).2
  rw [reading] at lower
  exact (electron_temperature_loss pos changed).not_ge (required.trans lower)

/-- The independently counted real births pay for the entire charged
startup stock in the whole homogeneous volume in the zero-auxiliary model. -/
theorem whole_gas_gain {b cost E : ℝ} (burn : 0.0121 ≤ b)
    (startup : cost ≤ 91.7) (release : 17500 ≤ E) : 2.30 * cost < E * b := by
  have energy := mul_le_mul_of_nonneg_right release (by linarith : 0 ≤ b)
  linarith

end PlasmaLean.Design.HotPressureControl
