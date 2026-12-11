/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InitialPressureSplit

/-! # Second-order pressure balance in a separated fuel buffer

Time is in seconds and pressure is in pascals. The hot core burns at the
accepted 15 keV rate. The cold probe uses the scalar kinetic stress and
its second velocity moment on a ball inside the gas.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FuelBufferCurvature

open Filter Set MeasureTheory
open scoped Topology

/-- The gamma score identities control the mean and variance of the normalized
kinetic energy. Here k bounds the slope of the logarithmic correction to the
gamma weight, and the variance equals the dimensionless heat capacity. -/
theorem capacity_from_score {mean variance score cov k : ℝ}
    (slope : k < 1) (mean_id : mean = 1.5 + score)
    (mean_bound : score ≤ k * mean) (variance_id : variance = mean + cov)
    (cov_bound : cov ≤ k * variance) : (1 - k) ^ 2 * variance ≤ 1.5 := by
  have hv : (1 - k) * variance ≤ mean := by linarith
  have h := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr slope.le)
  nlinarith only [h,mean_bound,mean_id]

/-- Count-weighted heat capacity of the two electrons and two fuel ions
per 15 keV initial pair. -/
theorem core_capacity {electron deuteron triton : ℝ}
    (e : (1 - 1.25 * (15 / 510 : ℝ)) ^ 2 * electron ≤ 1.5)
    (d : (1 - 1.25 * (15 / 1800000 : ℝ)) ^ 2 * deuteron ≤ 1.5)
    (t : (1 - 1.25 * (15 / 1800000 : ℝ)) ^ 2 * triton ≤ 1.5) :
    (2 * electron + deuteron + triton) / 4 < 1.56 := by linarith

/-- The accepted product energy in keV and heat capacity per charged particle
give a lower bound on the equilibrium-target pressure slope relative to the
actual hot reaction-pressure slope. Rates here share the factor n₀ b′. -/
theorem target_slope_fraction {release gain reaction : ℝ}
    (deposit : 3020 ≤ release) (matched : release - 1.56 * 15 ≤ 1.56 * gain)
    (trace : reaction ≤ (2 / 3) * (release + 0.024)) :
    0.95 * reaction < gain := by linarith

/-- Each hot parent loss hazard is at most 0.09 per second. Integrating
against the positive reaction-pressure kernel preserves their paired bound. -/
theorem reaction_tangent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (deposit hazards : Ω → ℝ) (weighted : Integrable deposit μ)
    (lost : Integrable (fun x => -(hazards x * deposit x)) μ)
    (positive : ∀ᵐ x ∂μ, 0 ≤ deposit x) (bound : ∀ᵐ x ∂μ, hazards x ≤ 0.18) :
    -(0.18 * ∫ x, deposit x ∂μ) ≤ ∫ x, -(hazards x * deposit x) ∂μ := by
  rw [← integral_const_mul, ← integral_neg]
  apply integral_mono_ae (weighted.const_mul 0.18).neg lost
  filter_upwards [positive, bound] with x hp hh
  exact neg_le_neg (mul_le_mul_of_nonneg_right hh hp)

/-- Initial pressure rise in the hot core under the specified zero-dipole
centre-of-momentum emission law. -/
theorem hot_pressure_rate {b slope : ℝ} (events : 0.0105 ≤ b)
    (deposition : 5e19 * 1.602176634e-16 * b * ((2 / 3) * (3420 - 6.1 - 400)) ≤ slope) :
    169000 < slope := by linarith

/-- Any tritium-free or initially inactive even reservoir whose unit-rate
gain matches the common hot slope needs a positive minimum relaxation rate. -/
theorem buffer_rate_floor {ν gap slope : ℝ} (rate : 0 ≤ ν)
    (gain : gap ≤ 480652.9902) (matching : slope = ν * gap) (hot : 169000 < slope) :
    0.35 < ν := by
  have h := mul_le_mul_of_nonneg_left gain rate
  linarith

/-- A just-refreshed cold parent can react only in the tail of the gain.
The two initial parent densities are each at most 7.525 × 10²¹ m⁻³. -/
theorem cold_reaction_tangent {ν gain : ℝ} (rate : 0 ≤ ν)
    (kernel : gain ≤ ν * (2 * (7.525e21) ^ 2 * 18e-22 * 3.2e-12 *
      ((2 / 3) * 4110 * 1.602176634e-16))) : gain ≤ 0.3 * ν := by
  have h : (2 * (7.525e21 : ℝ) ^ 2 * 18e-22 * 3.2e-12 *
      ((2 / 3) * 4110 * 1.602176634e-16)) ≤ 0.3 := by norm_num
  linarith only [kernel, mul_le_mul_of_nonneg_left h rate]

/-- The core acceleration, corrected by the measured buffer relaxation,
exceeds every possible cold reaction gain before accounting for transport.
The hot rate may be chosen independently in the stated interval. -/
theorem curvature_margin {S target Rp hot₂ νh νc coldR : ℝ}
    (slope : 169000 < S) (target_slope : 0.95 * S ≤ target)
    (loss : -(0.18 * S) ≤ Rp) (hot : hot₂ = νh * (target - S) + Rp)
    (core_rate : 0 ≤ νh) (core_cap : νh ≤ 2) (cold_rate : 0.35 ≤ νc)
    (cold_gain : coldR ≤ 0.3 * νc) :
    11800 < hot₂ + νc * S - coldR := by
  have h₁ := mul_nonneg core_rate (sub_nonneg.mpr target_slope)
  have h₂ := mul_nonneg (sub_nonneg.mpr core_cap) (show 0 ≤ S by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr cold_rate) (show 0 ≤ S - 0.3 by linarith)
  nlinarith only [h₁,h₂,h₃,hot,loss,cold_gain,slope]

/-- The same comparison for any spatially common constant frequency.
There is no imposed upper rate in this branch. -/
theorem common_rate_margin {S target Rp ν coldR : ℝ}
    (slope : 169000 < S) (gain : 0.95 * S ≤ target)
    (loss : -(0.18 * S) ≤ Rp) (cold_rate : 0.35 ≤ ν) (upper : coldR ≤ 0.3 * ν) :
    25000 < ν * target + Rp - coldR := by
  have h := mul_nonneg (sub_nonneg.mpr cold_rate)
    (show 0 ≤ target - 0.3 by linarith)
  nlinarith only [h,upper,slope,loss,gain]

/-- For the ball bump (1−|x|²)³, the positive radial part of its Hessian
has largest eigenvalue at most six before rescaling. -/
theorem radial_hessian_bound {s radial tangential : ℝ}
    (hr : radial = -6 * (1 - s) ^ 2 + 24 * s * (1 - s))
    (ht : tangential = -6 * (1 - s) ^ 2) : max radial tangential ≤ 6 := by
  apply max_le
  · nlinarith only [hr, sq_nonneg (1 - s), sq_nonneg (2 * s - 1)]
  · nlinarith only [ht,sq_nonneg (1 - s)]

/-- Normalizing the radial Hessian estimate uses only the signed radial
mean and the bound six on its negative part inside radius 1/√5. -/
theorem normalized_hessian_cost {negative cost : ℝ}
    (negative_part : negative ≤ 6 / (5 * Real.sqrt 5))
    (radial_mean : (16 / 105 : ℝ) * cost ≤
      3 * (-2 + 36 / 5 - 30 / 7 : ℝ) + negative) : cost < 22 := by
  have root : (2 : ℝ) ≤ Real.sqrt 5 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have bounded : 6 / (5 * Real.sqrt 5) ≤ 0.6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

/-- Any tritium-free interior point with matched first pressure derivative
places this lower bound on the required velocity-weighted spatial curvature,
or on the local time modulation of its frequency. -/
theorem required_cold_drive {hot₂ S ν coldR streaming modulation : ℝ}
    (gap : 11800 < hot₂ + ν * S - coldR)
    (second_balance : hot₂ + ν * S = streaming + coldR + modulation) :
    11800 < streaming + modulation := by linarith

/-- Spatial transport contribution to the normalized cold pressure probe.
The normalized ball bump has Hessian cost at most 22/R². -/
theorem ball_transport {R streaming : ℝ} (size : 1e10 ≤ R)
    (moment : streaming * R ^ 2 ≤ 22 * 480652.9902 * 299792458 ^ 2) :
    streaming < 9600 := by
  by_contra! large
  have radius : (1e10 : ℝ) ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr size
  have bound := mul_le_mul (show (9600 : ℝ) ≤ streaming from large) radius
    (by norm_num : 0 ≤ (1e10 : ℝ) ^ 2) (by linarith : 0 ≤ streaming)
  linarith

/-- Agreement of tested pressure and magnetic stress to first order still
leaves a positive pressure-force residual at quadratic order. -/
theorem quadratic_force_gap (residual : ℝ → ℝ) {hot₂ cold₂ : ℝ}
    (split : 2200 < hot₂ - cold₂)
    (expansion : Tendsto (fun t => residual t / t ^ 2) (𝓝[>] 0)
      (𝓝 ((hot₂ - cold₂) / 2))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1100 * t ^ 2 < residual t := by
  have h : 1100 < (hot₂ - cold₂) / 2 := by linarith
  filter_upwards [expansion (Ioi_mem_nhds h), self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  exact (lt_div_iff₀ (sq_pos_of_pos pos)).mp ht

open Contract

/-- The usual finite-pulse common-witness entry point excludes maintained
equilibrium when its second-order interior measurement has the stated
curvature gap. A first-order mismatch is already covered by N-381. -/
theorem no_robust_matched_buffer {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (residual : E → PulseHistory (spec d θ).duration → ℝ → ℝ)
    (balance : ∀ e h, c.equilibrium d θ e → realizes d θ e h →
      ∃ᶠ t in 𝓝[>] (0 : ℝ), residual e h t = 0)
    (launch : ∀ e h, realizes d θ e h → ∃ (a b ν S coldR stream : ℝ),
      11800 < a + ν * S - coldR ∧ b + ν * S = stream + coldR ∧ stream < 9600 ∧
      Tendsto (fun t => residual e h t / t ^ 2) (𝓝[>] 0) (𝓝 ((a - b) / 2))) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨e, h, he, _, same, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      robust θ admissible
  obtain ⟨a, b, ν, S, coldR, stream, hot, cold, transport, expansion⟩ := launch e h same
  have gap := quadratic_force_gap (residual e h) (by linarith : 2200 < a - b) expansion
  apply balance e h he same
  filter_upwards [gap, self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  exact ne_of_gt (lt_trans (mul_pos (by norm_num) (sq_pos_of_pos pos)) ht)

end PlasmaLean.Design.FuelBufferCurvature
