/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Proper temperature along a relativistic thermal pulse

The even and odd parts of massive on-shell streaming isolate the spacetime Killing
equations for the inverse-temperature vector. Along a chord its affineness gives an
upper bound for proper temperature from the two endpoint temperatures. Four velocity
samples price a sustained spatial contrast when the transport has a source. -/

public section
noncomputable section
namespace PlasmaLean.Kinetic.JuttnerTemperature
open MeasureTheory Set

/-- Evaluate the even part at total energies m, 2m and 3m in rest-energy units.
The mass term makes the constant coefficient sensitive to the spatial strain. -/
theorem even_mass_shell {mass strain bt scalar : ℝ} (hm : 0 < mass)
    (even : ∀ u ∈ ({1, 2, 3} : Set ℝ),
      mass ^ 2 * (u ^ 2 - 1) * strain - mass ^ 2 * u ^ 2 * bt + mass * u * scalar = 0) :
    strain = 0 ∧ bt = 0 ∧ scalar = 0 := by
  have h1 := even 1 (by simp)
  have h2 := even 2 (by simp)
  have h3 := even 3 (by simp)
  have hs : mass ^ 2 * strain = 0 := by linear_combination -3 * h1 + 3 * h2 - h3
  have hz := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hm.ne')
  subst strain
  have hb : mass ^ 2 * bt = 0 := by linear_combination h1 - h2 / 2
  have hv := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hm.ne')
  subst bt
  simpa [hm.ne'] using h1

/-- The dependence on total energy identifies the boost part of the Killing equation. -/
theorem odd_mass_shell {e₀ e₁ boost force : ℝ} (hd : e₀ ≠ e₁)
    (first : e₀ * boost + force = 0) (second : e₁ * boost + force = 0) :
    boost = 0 ∧ force = 0 := by
  have h : (e₀ - e₁) * boost = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)
  exact ⟨hz, by simpa [hz] using first⟩

/-- Commuting the first two partial derivatives and differentiating the Killing equation
in the last two indices annihilates every second derivative of the covector. -/
theorem killing_second_derivatives {ι : Type*} (D : ι → ι → ι → ℝ)
    (mixed : ∀ i j k, D i j k = D j i k) (killing : ∀ i j k, D i j k = -D i k j)
    (i j k : ι) : D i j k = 0 := by
  linarith only [mixed i j k, killing j i k, mixed j k i, killing k j i,
    mixed k i j, killing i k j]

/-- The inverse proper temperature equals the future Lorentz norm of the four-temperature.
Interpolating two timelike states bounds that norm below by the affine average of its
endpoint values. The proof is the ordinary triangle inequality on an augmented spatial space. -/
theorem inverse_temperature_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ v₁ : E) {b₀ b₁ q₀ q₁ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (left : ‖v₀‖ ^ 2 + q₀ ^ 2 ≤ b₀ ^ 2) (right : ‖v₁‖ ^ 2 + q₁ ^ 2 ≤ b₁ ^ 2) :
    ((1 - s) * q₀ + s * q₁) ^ 2 + ‖(1 - s) • v₀ + s • v₁‖ ^ 2 ≤
      ((1 - s) * b₀ + s * b₁) ^ 2 := by
  let lift (v : E) (q : ℝ) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (v, q)
  have norm_sq (v : E) (q : ℝ) : ‖lift v q‖ ^ 2 = ‖v‖ ^ 2 + q ^ 2 := by
    simpa [lift, Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 (lift v q)
  have first : ‖lift v₀ q₀‖ ≤ b₀ := by nlinarith [norm_sq v₀ q₀]
  have second : ‖lift v₁ q₁‖ ≤ b₁ := by nlinarith [norm_sq v₁ q₁]
  have h := norm_add_le ((1 - s) • lift v₀ q₀) (s • lift v₁ q₁)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
    Real.norm_of_nonneg hs.1] at h
  have ident : (1 - s) • lift v₀ q₀ + s • lift v₁ q₁ =
      lift ((1 - s) • v₀ + s • v₁) ((1 - s) * q₀ + s * q₁) := rfl
  rw [ident] at h
  have bound := h.trans (add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left second hs.1))
  simpa only [norm_sq, add_comm] using pow_le_pow_left₀ (norm_nonneg _) bound 2

/-- For a known affine inverse-temperature vector, an edge ceiling at the two ends of a
gas-filled chord bounds the proper temperature at its interior sample as well. -/
theorem proper_temperature_ceiling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ v₁ : E) {b₀ b₁ limit T s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hL : 0 < limit) (ht : 0 < T) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (left : ‖v₀‖ ^ 2 + limit⁻¹ ^ 2 ≤ b₀ ^ 2)
    (right : ‖v₁‖ ^ 2 + limit⁻¹ ^ 2 ≤ b₁ ^ 2)
    (proper : T⁻¹ ^ 2 = ((1 - s) * b₀ + s * b₁) ^ 2 - ‖(1 - s) • v₀ + s • v₁‖ ^ 2) :
    T ≤ limit := by
  have h := inverse_temperature_chord v₀ v₁ hs hb₀ hb₁ left right
  rw [show (1 - s) * limit⁻¹ + s * limit⁻¹ = limit⁻¹ by ring] at h
  have bound : limit⁻¹ ≤ T⁻¹ := by nlinarith [inv_pos.mpr ht]
  exact (inv_le_inv₀ hL ht).mp bound

/-- A probability measure reproducing the core four-temperature bounds the mass of any cold
boundary patch. On a Euclidean vessel the harmonic measure at the core reproduces affine
fields. The bound requires neither a wall reflection law nor a bound on the hot remainder. -/
theorem cold_boundary_weight {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : Y → E) (b T : Y → ℝ) (cold : Set Y) (hc : MeasurableSet cold)
    {core limit : ℝ} (hcore : 0 < core) (hlim : 0 < limit)
    (temperatures : ∀ᵐ y ∂μ, 0 ≤ b y ∧ 0 < T y ∧ ‖w y‖ ^ 2 + (T y)⁻¹ ^ 2 = b y ^ 2)
    (cold_bound : ∀ y ∈ cold, T y ≤ limit) (hb : Integrable b μ)
    (hi : Integrable (fun y => WithLp.toLp 2 (w y, cold.indicator (fun _ => limit⁻¹) y)) μ)
    (reproduces : core⁻¹ ^ 2 = (∫ y, b y ∂μ) ^ 2 - ‖∫ y, w y ∂μ‖ ^ 2) :
    μ.real cold * core ≤ limit := by
  let f (y : Y) := WithLp.toLp 2 (w y, cold.indicator (fun _ => limit⁻¹) y)
  have pointwise : ∀ᵐ y ∂μ, ‖f y‖ ≤ b y := by
    filter_upwards [temperatures] with y hy
    have sq := WithLp.prod_norm_sq_eq_of_L2 (f y)
    change ‖f y‖ ^ 2 = ‖w y‖ ^ 2 + ‖cold.indicator (fun _ => limit⁻¹) y‖ ^ 2 at sq
    rw [Real.norm_eq_abs, sq_abs] at sq
    by_cases h : y ∈ cold
    · rw [Set.indicator_of_mem h] at sq
      have order := (inv_le_inv₀ hlim hy.2.1).mpr (cold_bound y h)
      nlinarith only [sq, hy.1, hy.2.2, pow_le_pow_left₀ (inv_pos.mpr hlim).le order 2]
    · rw [Set.indicator_of_notMem h] at sq
      nlinarith only [sq, hy.1, hy.2.2, sq_nonneg (T y)⁻¹]
  have hn := (norm_integral_le_integral_norm f).trans (integral_mono_ae hi.norm hb pointwise)
  have hf : (∫ y, f y ∂μ).fst = ∫ y, w y ∂μ :=
    ((WithLp.fstL 2 ℝ E ℝ).integral_comp_comm hi).symm
  have hs : (∫ y, f y ∂μ).snd = μ.real cold * limit⁻¹ := by
    calc
      _ = ∫ y, cold.indicator (fun _ => limit⁻¹) y ∂μ :=
        ((WithLp.sndL 2 ℝ E ℝ).integral_comp_comm hi).symm
      _ = _ := integral_indicator_const _ hc
  have sq := WithLp.prod_norm_sq_eq_of_L2 (∫ y, f y ∂μ)
  rw [hf, hs, Real.norm_eq_abs, sq_abs] at sq
  have hh : μ.real cold * limit⁻¹ ≤ core⁻¹ := by
    nlinarith only [sq, reproduces, pow_le_pow_left₀ (norm_nonneg _) hn 2, inv_pos.mpr hcore]
  have quotient : μ.real cold / limit ≤ 1 / core := by simpa [div_eq_mul_inv] using hh
  simpa only [one_mul] using (div_le_div_iff₀ hlim hcore).mp quotient

/-- Antisymmetrization eliminates the even streaming and source terms. The odd part of
any source linear in velocity also cancels between the two energies. Here σ = c/|v|. -/
theorem four_sample_price {e₀ e₁ σ₀ σ₁ rp₀ rm₀ rp₁ rm₁ boost common M : ℝ}
    (he : e₀ ≤ e₁) (h₀ : 0 ≤ σ₀) (h₁ : 0 ≤ σ₁)
    (first : e₀ * boost + common = σ₀ * ((rp₀ - rm₀) / 2))
    (second : e₁ * boost + common = σ₁ * ((rp₁ - rm₁) / 2))
    (p₀ : |rp₀| ≤ M) (m₀ : |rm₀| ≤ M) (p₁ : |rp₁| ≤ M) (m₁ : |rm₁| ≤ M) :
    (e₁ - e₀) * |boost| ≤ (σ₁ + σ₀) * M := by
  have odd {p m : ℝ} (hp : |p| ≤ M) (hm : |m| ≤ M) : |(p - m) / 2| ≤ M := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
      (abs_le.mp hm).1, (abs_le.mp hm).2]
  have eq : (e₁ - e₀) * boost = σ₁ * ((rp₁ - rm₁) / 2) - σ₀ * ((rp₀ - rm₀) / 2) := by
    linarith only [first, second]
  rw [← abs_of_nonneg (sub_nonneg.mpr he), ← abs_mul, eq, add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁]
  exact add_le_add (mul_le_mul_of_nonneg_left (odd p₁ m₁) h₁)
    (mul_le_mul_of_nonneg_left (odd p₀ m₀) h₀)

/-- Integrate the boost defect over a straight core-to-edge segment in metres. -/
theorem chord_rate {L c err : ℝ} (hL : 0 ≤ L) (b deriv drift : ℝ → ℝ)
    (hb : ∀ s ∈ uIcc 0 L, HasDerivAt b (deriv s) s)
    (hi : IntervalIntegrable deriv volume 0 L) (hd : IntervalIntegrable drift volume 0 L)
    (price : ∀ s ∈ Icc 0 L, c * deriv s ≤ drift s + err) :
    c * (b L - b 0) ≤ (∫ s in 0..L, drift s) + L * err := by
  have h := intervalIntegral.integral_mono_on hL (hi.const_mul c)
    (hd.add (intervalIntegrable_const (c := err))) price
  simpa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hb hi] using h

/-- A bounded change in the integrated drift can support only a finite part of the chord
contrast throughout the pulse. The remaining contrast needs a velocity-dependent source. -/
theorem pulse_rate {T lower stock : ℝ} (hT : 0 ≤ T) (W rate : ℝ → ℝ)
    (hW : ∀ t ∈ uIcc 0 T, HasDerivAt W (rate t) t)
    (hi : IntervalIntegrable rate volume 0 T) (hr : ∀ t ∈ Icc 0 T, lower ≤ rate t)
    (he : W T - W 0 ≤ stock) : T * lower ≤ stock := by
  have h := intervalIntegral.integral_mono_on hT (intervalIntegrable_const (c := lower)) hi hr
  simpa [intervalIntegral.integral_eq_sub_of_hasDerivAt hW hi] using h.trans
    ((intervalIntegral.integral_eq_sub_of_hasDerivAt hW hi).le.trans he)

/-- The electron diagnostic uses four samples at kinetic energies 10 and 40 keV.
For a one-metre chord maintained for a microsecond the required maximal log rate
exceeds eleven billion per second. -/
theorem electron_example {M : ℝ}
    (balance : (1e-6 : ℝ) * (299792458 * 9.899 - (1 / 0.19 + 1 / 0.37) * M / 30) ≤ 2.02) :
    1.1e10 < M := by linarith only [balance]

/-- Relativistic speeds divided by c for the four momentum probes, using an electron rest
energy between 510 and 512 keV. -/
theorem electron_probe_speeds {m : ℝ} (hlo : 510 ≤ m) (hhi : m ≤ 512) :
    0.19 < Real.sqrt (10 * (2 * m + 10)) / (m + 10) ∧
      0.37 < Real.sqrt (40 * (2 * m + 40)) / (m + 40) := by
  constructor
  · apply (lt_div_iff₀ (by linarith)).2
    have hs : (101 : ℝ) < Real.sqrt (10 * (2 * m + 10)) := by
      apply (Real.lt_sqrt (by norm_num)).2
      linarith only [hlo]
    linarith only [hs, hhi]
  · apply (lt_div_iff₀ (by linarith)).2
    have hs : (205 : ℝ) < Real.sqrt (40 * (2 * m + 40)) := by
      apply (Real.lt_sqrt (by norm_num)).2
      linarith only [hlo]
    linarith only [hs, hhi]

end PlasmaLean.Kinetic.JuttnerTemperature
