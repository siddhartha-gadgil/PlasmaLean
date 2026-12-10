/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CollisionalThermalBurn
import Mathlib.Tactic

/-! # Energy-matched collisional fuel burn

Each isotropic species refreshes toward its own instantaneous energy-matched
thermal law. Accepted reaction losses are the only fuel-energy sink.
The collision-only Duhamel envelope is a subprobability mixture of thermal
laws. Temperatures are in keV and normalized mass starts at one. -/

public section
noncomputable section

namespace PlasmaLean.Design.ClosedCollisionalBurn

open MeasureTheory Set

/-- Integrating the actual BGK term against kinetic energy gives zero
when the targeted mean equals the instantaneous mean energy. -/
theorem bgk_energy_neutral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K f M : X → ℝ) (n ν : ℝ) (hf : Integrable (fun x => K x * f x) μ)
    (hM : Integrable (fun x => K x * M x) μ)
    (matched : n * (∫ x, K x * M x ∂μ) = ∫ x, K x * f x ∂μ) :
    (∫ x, K x * (ν * (n * M x - f x)) ∂μ) = 0 := by
  have h (x : X) : K x * (ν * (n * M x - f x)) =
      ν * (n * (K x * M x) - K x * f x) := by ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub (hM.const_mul n) hf, integral_const_mul, matched]
  ring

/-- With 200 keV per incident ion, a 15 keV initial equilibrium, and an
energy-matched thermal law, all refresh temperatures remain in the
certified interval through the first 4 percent of burn. -/
theorem refresh_temperature {b W θ : ℝ} (gate : b ≤ 0.04)
    (loss : 22.5 - 200 * b ≤ W) (upper : W ≤ 22.501)
    (lowerMean : (1 - b) * (1.5 * θ) ≤ W)
    (upperMean : θ ≤ 16 → W ≤ (1 - b) * (1.5 * θ + 0.001)) :
    10 ≤ θ ∧ θ ≤ 16 := by
  have mass : 0 < 1 - b := by linarith
  have hi : θ ≤ 16 := by
    by_contra! bad
    nlinarith only [lowerMean, upper, gate, mul_pos mass (sub_pos.mpr bad)]
  refine ⟨?_, hi⟩
  by_contra! bad
  nlinarith only [upperMean hi, loss, gate, mul_pos mass (sub_pos.mpr bad)]

/-- True survivor pressure temperature needs the relativistic second
moment correction. Half the pressure trace falls short of kinetic
energy by less than 0.001 keV per initially loaded ion in the model. -/
theorem survivor_pressure {b W halfTrace : ℝ} (gate : b ≤ 0.04)
    (loss : 22.5 - 200 * b ≤ W) (relativistic : W - halfTrace ≤ 0.001) :
    10.06 < (2 / 3 : ℝ) * halfTrace / (1 - b) := by
  apply (lt_div_iff₀ (by linarith : 0 < 1 - b)).mpr
  linarith

/-- Positive thermal envelope minus a reaction defect. Integrating on
the incoming product space bounds the lost clipped reaction response
by its cap times the difference of the pair masses. -/
theorem clipped_envelope {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k fuel env : X → ℝ) {cap : ℝ} (hf : Integrable fuel μ) (he : Integrable env μ)
    (hkf : Integrable (fun x => k x * fuel x) μ) (hke : Integrable (fun x => k x * env x) μ)
    (clip : ∀ᵐ x ∂μ, k x ≤ cap) (order : ∀ᵐ x ∂μ, fuel x ≤ env x) :
    (∫ x, k x * env x ∂μ) - cap * ((∫ x, env x ∂μ) - ∫ x, fuel x ∂μ) ≤
      ∫ x, k x * fuel x ∂μ := by
  have hd : Integrable (fun x => env x - fuel x) μ := he.sub hf
  have hk : Integrable (fun x => k x * env x - k x * fuel x) μ := hke.sub hkf
  have h := integral_mono_ae hk (hd.const_mul cap) (by
    filter_upwards [clip, order] with x hx ho
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ho)])
  rw [integral_sub hke hkf, integral_const_mul, integral_sub he hf] at h
  linarith only [h]

/-- Uniform thermal response is averaged over possibly different,
time-dependent temperatures of the incoming species. The reference
pair has subprobability mass A and the survivors have mass (1-b)². -/
theorem mixture_rate {C cap A b response : ℝ} (hC : C ≤ cap) (hA : A ≤ 1)
    (clipped : C * A - cap * (A - (1 - b) ^ 2) ≤ response) :
    C - cap * (2 * b - b ^ 2) ≤ response := by
  nlinarith only [clipped, mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hA)]

/-- Convert the two-particle missing-mass factor to a uniform derivative
floor over a burn-fraction stage with fixed right endpoint. -/
theorem stage_floor {b right C cap d response : ℝ} (hb : b ≤ right) (hr : right ≤ 1)
    (hk : 0 ≤ cap) (actual : 0.005 * response ≤ d)
    (bound : C - cap * (2 * b - b ^ 2) ≤ response) :
    0.005 * (C - cap * (2 * right - right ^ 2)) ≤ d := by
  have h : 2 * b - b ^ 2 ≤ 2 * right - right ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2 - right - b by linarith)]
  linarith only [actual, bound, mul_le_mul_of_nonneg_left h hk]

/-- A rate bound is required only before a gate is reached. The mean
value theorem and continuity give a strictly interior first passage
within the proposed interval, even with no control beyond that gate. -/
theorem hits_gate {s T gate speed : ℝ} (b db : ℝ → ℝ) (ht : s < T)
    (start : b s < gate) (timeBudget : gate - b s < speed * (T - s))
    (cont : ContinuousOn b (Icc s T)) (diff : ∀ t ∈ Ioo s T, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo s T, b t ≤ gate → speed ≤ db t) :
    ∃ t ∈ Ioo s T, b t = gate := by
  by_contra missing
  have below (t : ℝ) (hts : t ∈ Ioo s T) : b t < gate := by
    by_contra! large
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hts.1.le
      (cont.mono (Icc_subset_Icc_right hts.2.le)) ⟨start.le, large⟩
    apply missing
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2.trans_lt hts.2⟩, he⟩
    rintro rfl
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope b db ht cont diff
  have hc' := rate c hc (below c hc).le
  rw [hslope] at hc'
  have endpoint : gate < b T := by
    linarith only [timeBudget, (le_div_iff₀ (sub_pos.mpr ht)).mp hc']
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.le cont ⟨start.le, endpoint.le⟩
  apply missing
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, he⟩ <;> rintro rfl <;> linarith

/-- Four independent intervals from the same microscopic law. The
per-stage floors apply whenever b is below the respective right gate.
The crossing of 4 percent occurs before 10.87 seconds. -/
theorem four_percent_clock (b db : ℝ → ℝ) (initial : b 0 = 0)
    (cont : ContinuousOn b (Icc 0 11)) (diff : ∀ t ∈ Ioo 0 11, HasDerivAt b (db t) t)
    (rates : ∀ t ∈ Ioo 0 11,
      (b t ≤ 0.01 → 0.005 * 1.6264 ≤ db t) ∧ (b t ≤ 0.02 → 0.005 * 1.1575 ≤ db t) ∧
      (b t ≤ 0.03 → 0.005 * 0.7161 ≤ db t) ∧ (b t ≤ 0.04 → 0.005 * 0.3915 ≤ db t)) :
    ∃ t ∈ Ioo (0 : ℝ) 10.87, b t = 0.04 := by
  have step {s T g v : ℝ} (hs : 0 ≤ s) (hT : T ≤ 11) (ht : s < T) (below : b s < g)
      (margin : g - b s < v * (T - s)) (slope : ∀ t ∈ Ioo 0 11, b t ≤ g → v ≤ db t) :=
    hits_gate b db ht below margin (cont.mono (Icc_subset_Icc hs hT))
      (fun t h => diff t ⟨hs.trans_lt h.1, h.2.trans_le hT⟩)
      (fun t h => slope t ⟨hs.trans_lt h.1, h.2.trans_le hT⟩)
  obtain ⟨t₁, h₁, e₁⟩ := step (s := 0) (T := 1.23) (g := 0.01) (v := 0.005 * 1.6264)
    le_rfl (by norm_num) (by norm_num) (by norm_num [initial]) (by norm_num [initial])
    (fun t ht => (rates t ht).1)
  obtain ⟨t₂, h₂, e₂⟩ := step (s := t₁) (T := 2.96) (g := 0.02) (v := 0.005 * 1.1575)
    h₁.1.le (by norm_num) (by linarith [h₁.2]) (by linarith) (by linarith [h₁.2])
    (fun t ht => (rates t ht).2.1)
  obtain ⟨t₃, h₃, e₃⟩ := step (s := t₂) (T := 5.76) (g := 0.03) (v := 0.005 * 0.7161)
    (h₁.1.trans h₂.1).le (by norm_num) (by linarith [h₂.2]) (by linarith) (by linarith [h₂.2])
    (fun t ht => (rates t ht).2.2.1)
  obtain ⟨t₄, h₄, e₄⟩ := step (s := t₃) (T := 10.87) (g := 0.04) (v := 0.005 * 0.3915)
    ((h₁.1.trans h₂.1).trans h₃.1).le (by norm_num) (by linarith [h₃.2]) (by linarith)
    (by linarith [h₃.2]) (fun t ht => (rates t ht).2.2.2)
  exact ⟨t₄, ⟨((h₁.1.trans h₂.1).trans h₃.1).trans h₄.1, h₄.2⟩, e₄⟩

/-- A mixture of any of the allowed fuel reference temperatures has microscopic
response at most 3.21 in units of 10⁻²² m³/s. This rules out arbitrarily early
crossing for any finite or time-dependent self-collision frequencies. -/
theorem gate_minimum_time {T : ℝ} (hT : 0 < T) (b : ℝ → ℝ) (hb : b 0 = 0)
    (cont : ContinuousOn b (Icc 0 T)) (diff : DifferentiableOn ℝ b (Ioo 0 T))
    (rate : ∀ t ∈ Ioo 0 T, deriv b t ≤ 0.005 * 3.21) (gate : 0.04 ≤ b T) :
    8 / 3.21 ≤ T := by
  obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope b hT cont diff
  have hd := rate t ht
  rw [slope, hb, sub_zero, sub_zero] at hd
  linarith only [(div_le_iff₀ hT).mp hd, gate]

/-- Count all remaining edge fuel as available for additional births and give
the collector unlimited time after the gate. Even this upper income falls
below startup at the stated protected fraction and efficiency product. -/
theorem gate_intact_energy {T share visible edge credit : ℝ}
    (clock : 8 / 3.21 ≤ T) (deep : 0.99 ≤ share) (hv : 0 ≤ visible)
    (ends : 2 * T * visible ≤ 180 * (1 - share)) (fuel : edge ≤ 1 - share)
    (budget : credit ≤ 200 * 18 * (0.04 * visible + edge)) : credit < 88.1 := by
  have scaled := mul_le_mul_of_nonneg_right clock hv
  nlinarith only [ends, scaled, deep, fuel, budget]

end PlasmaLean.Design.ClosedCollisionalBurn
