/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Pressure of a time-dependent collisionless collar

Compact, non-grazing spectral changes give a signed pressure weight and a
bounded inverse normal speed. Some even flight-time moment detects every
nonzero change in wall pressure. The finite stopping criterion below allows
arbitrary sign cancellations between momenta and species.
-/

public section
noncomputable section

namespace PlasmaLean.Design.PressureClockRigidity

open MeasureTheory

/-- Repeated subtraction of consecutive power moments multiplies the integrand
by a power of one minus the observable. -/
private theorem mixed_moment_eq (F : ℕ → ℕ → ℝ) (N : ℕ)
    (step : ∀ i j, F (i + 1) j = F i j - F i (j + 1))
    (vanish : ∀ k, 0 < k → k ≤ N → F 0 k = 0) :
    ∀ i j, i + j ≤ N → F i j = F 0 j := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro j room
    rw [step, ih j (by omega), ih (j + 1) (by omega), vanish (j + 1) (by omega) (by omega)]
    exact sub_zero _

/-- Let `u` be the square of the ratio of the minimum active normal speed to
the particle's normal speed. On the active support, `0 < lo ≤ u ≤ 1`. If
the residual bound after `N` subtractions is smaller than the pressure
change, one of the first `N` positive moments is nonzero. -/
theorem exists_detecting_power {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f u : X → ℝ) {lo : ℝ} (N : ℕ)
    (range : ∀ᵐ x ∂μ, f x ≠ 0 → lo ≤ u x ∧ u x ≤ 1)
    (hf : Integrable f μ)
    (mixed : ∀ i j : ℕ, Integrable (fun x => f x * u x ^ j * (1 - u x) ^ i) μ)
    (detect : (∫ x, |f x| ∂μ) * (1 - lo) ^ N < |∫ x, f x ∂μ|) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ (∫ x, f x * u x ^ k ∂μ) ≠ 0 := by
  let F (i j : ℕ) := ∫ x, f x * u x ^ j * (1 - u x) ^ i ∂μ
  by_contra! h
  have step (i j : ℕ) : F (i + 1) j = F i j - F i (j + 1) := by
    unfold F
    rw [← integral_sub (mixed i j) (mixed i (j + 1))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [pow_succ]
    ring
  have vanish (k : ℕ) (pos : 0 < k) (bound : k ≤ N) : F 0 k = 0 := by
    simpa [F] using h k pos bound
  have equality := mixed_moment_eq F N step vanish N 0 (by omega)
  have atZero : (∫ x, f x * (1 - u x) ^ N ∂μ) = ∫ x, f x ∂μ := by
    simpa [F] using equality
  have major : ∀ᵐ x ∂μ, |f x * (1 - u x) ^ N| ≤ |f x| * (1 - lo) ^ N := by
    filter_upwards [range] with x hx
    by_cases z : f x = 0
    · simp [z]
    obtain ⟨lower, upper⟩ := hx z
    rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr upper)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr upper) (by linarith) N) (abs_nonneg _)
  have lint : Integrable (fun x => |f x * (1 - u x) ^ N|) μ := by
    simpa using (mixed N 0).abs
  have est := integral_mono_ae lint (hf.abs.mul_const ((1-lo)^N)) major
  rw [integral_mul_const] at est
  have tri : |∫ x, f x * (1 - u x) ^ N ∂μ| ≤ ∫ x, |f x * (1 - u x) ^ N| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun x => f x * (1 - u x) ^ N))
  rw [atZero] at tri
  exact (not_lt_of_ge (tri.trans est)) detect

/-- With a strictly positive lower speed ratio and a nonzero wall pressure
change, the finite detection criterion always terminates. -/
theorem exists_nonzero_flight_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f u : X → ℝ) {lo : ℝ} (loPos : 0 < lo)
    (range : ∀ᵐ x ∂μ, f x ≠ 0 → lo ≤ u x ∧ u x ≤ 1)
    (hf : Integrable f μ)
    (mixed : ∀ i j : ℕ, Integrable (fun x => f x * u x ^ j * (1 - u x) ^ i) μ)
    (change : (∫ x, f x ∂μ) ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (∫ x, f x * u x ^ k ∂μ) ≠ 0 := by
  have pos := abs_pos.mpr change
  have tri : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
  have tot := pos.trans_le tri
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos pos tot) (by linarith : 1 - lo < 1)
  have detect := (lt_div_iff₀ tot).mp hN
  obtain ⟨k, hk, _, hn⟩ := exists_detecting_power μ f u N range hf mixed
    (by simpa only [mul_comm] using detect)
  exact ⟨k, hk, hn⟩

/-- A finite-order affine autonomous linear differential relation with
nonzero leading coefficient. The sum contains only lower derivatives. -/
def HasPressureODE (I : Set ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (a b : ℝ) (c : ℕ → ℝ), 0 < n ∧ a ≠ 0 ∧
    ∀ t ∈ I, a * iteratedDeriv n w t + b +
      ∑ j ∈ Finset.range n, c j * iteratedDeriv j w t = 0

/-- An open collar with spatially constant pressure makes all its normal
derivatives vanish. Applied to the characteristic derivative identities,
this forces a finite-order ODE on the prescribed time dependence. -/
theorem ode_of_isobaric_jets {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f u : X → ℝ) {lo : ℝ} (loPos : 0 < lo)
    (range : ∀ᵐ x ∂μ, f x ≠ 0 → lo ≤ u x ∧ u x ≤ 1)
    (hf : Integrable f μ)
    (mixed : ∀ i j : ℕ, Integrable (fun x => f x * u x ^ j * (1 - u x) ^ i) μ)
    (change : (∫ x, f x ∂μ) ≠ 0) (I : Set ℝ) (w : ℝ → ℝ)
    (jet : ∀ k : ℕ, 0 < k → ∃ (b : ℝ) (c : ℕ → ℝ), ∀ t ∈ I,
      (∫ x, f x * u x ^ k ∂μ) * iteratedDeriv (2*k) w t + b +
        ∑ j ∈ Finset.range (2*k), c j * iteratedDeriv j w t = 0) :
    HasPressureODE I w := by
  obtain ⟨k, hk, hn⟩ := exists_nonzero_flight_moment μ f u loPos range hf mixed change
  obtain ⟨b, c, eq⟩ := jet k hk
  exact ⟨2*k, _, b, c, by omega, hn, eq⟩

/-- The second normal derivative of a transported boundary packet. Its
amplitude and flight time depend on distance, and the pressure history is
sampled at the signed contact time. -/
theorem second_flight_derivative (A τ w : ℝ → ℝ) (t : ℝ)
    (amp : ContDiff ℝ 2 A) (flight : ContDiff ℝ 2 τ) (clock : ContDiff ℝ 2 w)
    (atWall : τ 0 = 0) :
    iteratedDeriv 2 (fun z => A z * w (t + τ z)) 0 =
      iteratedDeriv 2 A 0 * w t +
        (2 * deriv A 0 * deriv τ 0 + A 0 * iteratedDeriv 2 τ 0) * deriv w t +
        A 0 * deriv τ 0 ^ 2 * iteratedDeriv 2 w t := by
  let arrival := fun z => t + τ z
  have arr : ContDiff ℝ 2 arrival := contDiff_const.add flight
  have val : arrival 0 = t := by simp [arrival, atWall]
  have slope : deriv arrival 0 = deriv τ 0 := deriv_const_add t
  have acc : iteratedDeriv 2 arrival 0 = iteratedDeriv 2 τ 0 := by
    exact iteratedDeriv_const_add (by decide) t
  have first := deriv_comp (x := (0:ℝ)) (clock.differentiable (by decide)).differentiableAt
    (arr.differentiable (by decide)).differentiableAt
  have second := iteratedDeriv_comp_two (x := (0:ℝ)) clock.contDiffAt arr.contDiffAt
  change iteratedDeriv 2 (A * (w ∘ arrival)) 0 = _
  rw [iteratedDeriv_mul amp.contDiffAt (clock.comp arr).contDiffAt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.choose, Nat.cast_one,
    Nat.cast_add, Nat.cast_zero, Nat.reduceSub,
    one_mul, Function.comp_apply]
  rw [second, first, val, slope, acc]
  ring

/-- In the flat limit of the single-contact construction, the pressure
coefficient changes equal and opposite high-shell counts. The second normal
derivative sees a strictly increasing radial weight m γ / 3. -/
theorem two_shell_second_coefficient {angular m low high q : ℝ}
    (directions : 0 < angular) (mass : 0 < m) (ordered : low < high)
    (unitPressure : 0 < q) :
    0 < angular * (m * high - m * low) / (42 * q) := by
  have incr : 0 < m * high - m * low := sub_pos.mpr (mul_lt_mul_of_pos_left ordered mass)
  positivity

/-- Charged energy deposited per surviving fuel pair forces a pressure gap
in the instantaneous thermal target at late times. Energies use keV per
initial pair, and the counts at exhaustion are two electrons and one alpha. -/
theorem thermal_pressure_gap {s θ θlim U Ulim base baseLim : ℝ}
    (survivors : 0 ≤ s) (temp : θ ≤ 812)
    (missing : 3020 * s ≤ Ulim - U) (comp : base ≤ U)
    (limitEq : Ulim = baseLim) (heatCap : baseLim - base ≤ 9 * (θlim - θ)) :
    190 * s ≤ 3 * θlim - (3 + s) * θ := by
  nlinarith [mul_nonneg survivors (sub_nonneg.mpr temp)]

/-- Unit-rate relaxation tracks the thermal target closely enough to
retain the leading pressure defect once its error is quadratic in survivors. -/
theorem pressure_gap_after_relaxation {s p target limit C : ℝ}
    (survivors : 0 ≤ s) (gap : 190 * s ≤ limit - target)
    (tracking : p - target ≤ C * s ^ 2) (late : C * s ≤ 95) :
    95 * s ≤ limit - p := by
  nlinarith [mul_nonneg survivors (sub_nonneg.mpr late)]

/-- A positive inverse-time defect rules out the exponential approach to the
limit required of a convergent exponential polynomial. -/
theorem inverse_time_excludes_exponential (p : ℝ → ℝ) {limit c rate : ℝ}
    (cPos : 0 < c) (ratePos : 0 < rate)
    (tail : ∀ᶠ t in Filter.atTop, c ≤ t * (limit - p t)) :
    ¬ ∃ A : ℝ, ∀ᶠ t in Filter.atTop, limit - p t ≤ A * Real.exp (-(rate*t)) := by
  rintro ⟨A, upper⟩
  have grow : Filter.Tendsto (fun t : ℝ => rate*t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop ratePos
  have decay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp grow).const_mul (A/rate)
  have small : ∀ᶠ t : ℝ in Filter.atTop, (A/rate) * (rate*t * Real.exp (-(rate*t))) < c := by
    simpa [Function.comp_def] using decay.eventually_lt_const (by simpa using cPos)
  obtain ⟨t, ht, hu, hs, hpos⟩ :=
    (tail.and (upper.and (small.and (Filter.eventually_ge_atTop (0:ℝ))))).exists
  have iden : (A/rate) * (rate*t * Real.exp (-(rate*t))) =
      t * (A * Real.exp (-(rate*t))) := by
    field_simp
  rw [iden] at hs
  exact (not_lt_of_ge (ht.trans (mul_le_mul_of_nonneg_left hu hpos))) hs

end PlasmaLean.Design.PressureClockRigidity
