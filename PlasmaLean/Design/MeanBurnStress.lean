/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BurnEquilibriumDistance
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Magnetic fluctuations required by time-averaged force balance

Use a probability measure on observation times. At each time the spatial
Hilbert norm is the magnetic RMS on the bore. A fixed spatial stress test can
be averaged exactly, including the quadratic contribution of unresolved fields.
-/
public section
noncomputable section
namespace PlasmaLean.Design.MeanBurnStress
open MeasureTheory
open scoped RealInnerProductSpace

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centered fluctuation contributes only its own quadratic stress.
The time measure may be discrete, continuous or supported on a shorter gate. -/
theorem mean_stress [CompleteSpace E] (ν : Measure T) [IsProbabilityMeasure ν] (A : E →L[ℝ] E)
    (M : E) (b : T → E) (hi : Integrable b ν) (center : ∫ t, b t ∂ν = 0)
    (hq : Integrable (fun t => ⟪b t, A (b t)⟫) ν) :
    (∫ t, ⟪M + b t, A (M + b t)⟫ ∂ν) =
      ⟪M, A M⟫ + ∫ t, ⟪b t, A (b t)⟫ ∂ν := by
  have ha := A.integrable_comp hi
  have h₁ : (∫ t, ⟪M, A (b t)⟫ ∂ν) = 0 := by
    rw [integral_inner ha, A.integral_comp_comm hi, center, map_zero, inner_zero_right]
  have h₂ : (∫ t, ⟪b t, A M⟫ ∂ν) = 0 := by
    simp_rw [real_inner_comm (A M) (b _)]
    rw [integral_inner hi, center, inner_zero_right]
  simp_rw [map_add, inner_add_left, inner_add_right]
  rw [integral_add (f := fun t => ⟪M, A M⟫ + ⟪M, A (b t)⟫)
    (g := fun t => ⟪b t, A M⟫ + ⟪b t, A (b t)⟫)
    ((integrable_const _).add (ha.const_inner M)) ((hi.inner_const _).add hq),
    integral_add (integrable_const (⟪M, A M⟫ : ℝ)) (ha.const_inner M),
    integral_add (hi.inner_const (A M)) hq]
  simp [h₁, h₂]

/-- The total measured mean-square departure from a fixed guide splits into
the squared shift of the mean field and centered fluctuation power. -/
theorem variance_identity [CompleteSpace E] (ν : Measure T) [IsProbabilityMeasure ν] (M H : E)
    (b : T → E) (hi : Integrable b ν) (center : ∫ t, b t ∂ν = 0)
    (hs : Integrable (fun t => ‖b t‖ ^ 2) ν) :
    (∫ t, ‖M - H + b t‖ ^ 2 ∂ν) = ‖M - H‖ ^ 2 + ∫ t, ‖b t‖ ^ 2 ∂ν := by
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using
    mean_stress ν (ContinuousLinearMap.id ℝ E) (M - H) b hi center
      (by simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using hs)

/-- An upper bound on the centered magnetic stress needs only mean-square
field data. No control of the time frequency or the current is required. -/
theorem covariance_price (ν : Measure T) (A : E →L[ℝ] E) (b : T → E)
    (hq : Integrable (fun t => ⟪b t, A (b t)⟫) ν)
    (hs : Integrable (fun t => ‖b t‖ ^ 2) ν) :
    |∫ t, ⟪b t, A (b t)⟫ ∂ν| ≤ ‖A‖ * ∫ t, ‖b t‖ ^ 2 ∂ν := by
  calc
    _ ≤ ∫ t, |⟪b t, A (b t)⟫| ∂ν := by
      simpa using norm_integral_le_integral_norm (μ := ν) (fun t => ⟪b t, A (b t)⟫)
    _ ≤ ∫ t, ‖A‖ * ‖b t‖ ^ 2 ∂ν := by
      apply integral_mono hq.abs (hs.const_mul _)
      intro t
      calc
        _ ≤ ‖b t‖ * ‖A (b t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖b t‖ * (‖A‖ * ‖b t‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

/-- Pressure and all force terms are already averaged over the same time
measure. A changing magnetic field needs either a shift of its mean or
mean-square fluctuations capable of carrying the missing stress. -/
theorem average_error_budget [CompleteSpace E] (ν : Measure T) [IsProbabilityMeasure ν]
    (A : E →L[ℝ] E) (H M : E) (b : T → E) (hi : Integrable b ν)
    (center : ∫ t, b t ∂ν = 0) (hq : Integrable (fun t => ⟪b t, A (b t)⟫) ν)
    (hs : Integrable (fun t => ‖b t‖ ^ 2) ν) {μ f gap price : ℝ}
    (balance : |2 * μ * f * gap + ((∫ t, ⟪M + b t, A (M + b t)⟫ ∂ν) - ⟪H, A H⟫)| ≤
      2 * μ * price) :
    2 * μ * f * gap ≤ 2 * μ * price +
      ‖A‖ * (2 * ‖H‖ * ‖M - H‖ + ‖M - H‖ ^ 2 + ∫ t, ‖b t‖ ^ 2 ∂ν) := by
  rw [mean_stress ν A M b hi center hq] at balance
  have mag := BurnEquilibriumDistance.magnetic_stress_price A H (M - H)
  rw [add_sub_cancel] at mag
  linarith only [(abs_le.mp balance).2, (abs_le.mp mag).1,
    (abs_le.mp (covariance_price ν A b hq hs)).1]

/-- Apply the compact test directly to a mean field and its time series of
fluctuations, using two independent pressure error allowances of 10 kPa. -/
theorem bore_mean_budget [CompleteSpace E] (ν : Measure T) [IsProbabilityMeasure ν]
    (A : E →L[ℝ] E) (H M : E) (b : T → E) (hi : Integrable b ν)
    (center : ∫ t, b t ∂ν = 0) (hq : Integrable (fun t => ⟪b t, A (b t)⟫) ν)
    (hs : Integrable (fun t => ‖b t‖ ^ 2) ν) {μ f gap price d variance : ℝ}
    (hm : 0 < μ) (frac : 0.277 ≤ f) (measured : 429000 - 1 - 20000 ≤ gap)
    (op : ‖A‖ ≤ 1.000001) (guide : ‖H‖ ≤ 5.01) (shift : ‖M - H‖ ≤ d)
    (power : (∫ t, ‖b t‖ ^ 2 ∂ν) ≤ variance)
    (balance : |2 * μ * f * gap + ((∫ t, ⟪M + b t, A (M + b t)⟫ ∂ν) - ⟪H, A H⟫)| ≤
      2 * μ * price) :
    2 * μ * 0.277 * (429000 - 1 - 20000) ≤
      2 * μ * price + 1.000001 * (2 * 5.01 * d + d ^ 2 + variance) := by
  have field := average_error_budget ν A H M b hi center hq hs balance
  have nonnegVar : 0 ≤ ∫ t, ‖b t‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hf : 0 ≤ f := by linarith only [frac]
  calc
    _ ≤ 2 * μ * f * gap := mul_le_mul
      (mul_le_mul_of_nonneg_left frac (by positivity)) measured (by norm_num)
      (mul_nonneg (by positivity) hf)
    _ ≤ _ := field
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul op _ (by positivity) (by norm_num)
      have lin := mul_le_mul (mul_le_mul_of_nonneg_left guide (by norm_num : (0 : ℝ) ≤ 2))
        shift (norm_nonneg _) (by norm_num)
      have sq := mul_self_le_mul_self (norm_nonneg _) shift
      linarith only [lin, sq, power]

/-- The 429 kPa operating floor, a 1 Pa cold edge, two 10 kPa measurement
errors and at most 1 mT mean departure force over 522 mT RMS fluctuations. -/
theorem fluctuations_required {μ σ : ℝ} (hm : 1.25e-6 ≤ μ) (hs : 0 ≤ σ)
    (budget : 2 * μ * 0.277 * (429000 - 1 - 20000) ≤
      1.000001 * (2 * 5.01 * 0.001 + 0.001 ^ 2 + σ ^ 2)) : 0.522 < σ := by
  by_contra! h
  linarith only [budget, hm, mul_self_le_mul_self hs h]

/-- Exclude a magnetic time series by its mean and fluctuation measurements
directly, without assuming that any instantaneous field is in equilibrium. -/
theorem no_mean_force_balance [CompleteSpace E] (ν : Measure T) [IsProbabilityMeasure ν]
    (A : E →L[ℝ] E) (H M : E) (b : T → E) (hi : Integrable b ν)
    (center : ∫ t, b t ∂ν = 0) (hq : Integrable (fun t => ⟪b t, A (b t)⟫) ν)
    (hs : Integrable (fun t => ‖b t‖ ^ 2) ν) {μ f gap : ℝ}
    (hm : 1.25e-6 ≤ μ) (frac : 0.277 ≤ f) (hotCold : 429000 - 1 - 20000 ≤ gap)
    (op : ‖A‖ ≤ 1.000001) (guide : ‖H‖ ≤ 5.01) (shift : ‖M - H‖ ≤ 0.001)
    (power : (∫ t, ‖b t‖ ^ 2 ∂ν) ≤ 0.522 ^ 2) :
    2 * μ * f * gap + ((∫ t, ⟪M + b t, A (M + b t)⟫ ∂ν) - ⟪H, A H⟫) ≠ 0 := by
  intro eqn
  have budget := bore_mean_budget ν A H M b hi center hq hs (price := 0) (by linarith only [hm])
    frac hotCold op guide shift power (by rw [eqn]; simp)
  exact (lt_irrefl (0.522 : ℝ)) (fluctuations_required hm (by norm_num) (by simpa using budget))

/-- With at most 10 mT RMS fluctuations, a force-balanced mean field must
depart from the reference guide by over 28 mT RMS. -/
theorem mean_shift_required {μ d : ℝ} (hm : 1.25e-6 ≤ μ) (hd : 0 ≤ d)
    (budget : 2 * μ * 0.277 * (429000 - 1 - 20000) ≤
      1.000001 * (2 * 5.01 * d + d ^ 2 + 0.010 ^ 2)) : 0.028 < d := by
  by_contra! h
  linarith only [budget, hm, h, mul_self_le_mul_self hd h]

/-- If both the mean shift and centered fluctuations are at most 1 mT, the
required averaged nonmagnetic work exceeds 109 kPa in the compact test. -/
theorem missing_mean_stress {μ price : ℝ} (hm : 1.25e-6 ≤ μ)
    (budget : 2 * μ * 0.277 * (429000 - 1 - 20000) ≤
      2 * μ * price + 1.000001 * (2 * 5.01 * 0.001 + 0.001 ^ 2 + 0.001 ^ 2)) :
    109000 < price := by
  by_contra! h
  have hμ : 0 ≤ μ := by linarith only [hm]
  linarith only [budget, hm, mul_le_mul_of_nonneg_left h hμ]

/-- A regular pulse can carry this work as stored momentum. If other stresses
cost at most 1 kPa, the stated 1.5-second impulse is forced by the bore test. -/
theorem endpoint_momentum {ℓ p jump : ℝ} (hl : 0 < ℓ) (hp : 109000 < p)
    (ledger : 1.5 * (p - 1000) ≤ 0.263 * ℓ * jump) :
    615000 / ℓ < jump := by
  apply (div_lt_iff₀ hl).2
  linarith only [ledger, hp]

/-- Relate the weak momentum impulse to the volume mean of the magnitude
of the actual change in momentum density. The test is the bore displacement. -/
theorem impulse_from_test {X : Type*} [MeasurableSpace X] (vol : Measure X)
    (g a : X → E) {ℓ p : ℝ} (hl : 0 < ℓ) (hp : 109000 < p)
    (hg : Integrable g vol) (ha : ∀ᵐ x ∂vol, ‖a x‖ ≤ 0.263 * ℓ)
    (hi : Integrable (fun x => ⟪g x, a x⟫) vol)
    (balance : 1.5 * (p - 1000) ≤ ∫ x, ⟪g x, a x⟫ ∂vol) :
    615000 / ℓ < ∫ x, ‖g x‖ ∂vol := by
  apply endpoint_momentum hl hp
  calc
    _ ≤ _ := balance
    _ ≤ ∫ x, (0.263 * ℓ) * ‖g x‖ ∂vol := by
      apply integral_mono_ae hi (hg.norm.const_mul _)
      filter_upwards [ha] with x hx
      exact (real_inner_le_norm _ _).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (norm_nonneg (g x)))
    _ = _ := integral_const_mul _ _

end PlasmaLean.Design.MeanBurnStress
