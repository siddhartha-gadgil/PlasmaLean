/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.VacuumGapFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Finite-time signed transport through a slowly varying profile

The weighted local PDE comparison and the physical frozen distributions
come from N-275 and N-279. These bridges use an actual measure-preserving
reflection, momentum moments, temporal prefixes and a dilation normalization.
-/

public section
open MeasureTheory Set
namespace PlasmaLean.Design.SlowProfileTransport

/-- A spatial cutoff and the mixed fundamental theorem of calculus express
point evaluation as an integral of a Hilbert-valued spatial derivative.
This estimate converts its spatial L² bound to a momentum Hilbert norm. -/
theorem cube_evaluation {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (derivative : X → E) (h : MemLp derivative 2 μ) {atPoint : E}
    (hrep : atPoint = ∫ y, derivative y ∂μ) :
    ‖atPoint‖ ≤ Real.sqrt (∫ y, ‖derivative y‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
  rw [hrep]
  exact (norm_integral_le_integral_norm _).trans
    (Stability.VacuumGapFlux.gap_l1_bound μ h)

/-- An even momentum window and even frozen law have zero signed moment
against an odd velocity component, including windows with sharp endpoints. -/
theorem frozen_window_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (flip : X ≃ᵐ X) (hm : MeasurePreserving flip μ μ) (window kernel frozen : X → ℝ)
    (hw : ∀ p, window (flip p) = window p) (hk : ∀ p, kernel (flip p) = -kernel p)
    (hf : ∀ p, frozen (flip p) = frozen p) :
    (∫ p, window p * kernel p * frozen p ∂μ) = 0 := by
  let g := fun p => window p * kernel p * frozen p
  have hodd (p : X) : g (flip p) = -g p := by dsimp [g]; rw [hw, hk, hf]; ring
  have hi := hm.integral_comp' g
  rw [show (fun p => g (flip p)) = fun p => -g p from funext hodd, integral_neg] at hi
  change (∫ p, g p ∂μ) = 0
  linarith

/-- Weighted Cauchy–Schwarz for the measured signed flux. The cutoff can
be any bounded measurable momentum window whose frozen signed moment
vanishes. The norms on the right do not depend on the selected window. -/
theorem weighted_window_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f frozen kernel weight window : X → ℝ) (hw : ∀ p, 0 < weight p)
    (hwindow : ∀ p, |window p| ≤ 1)
    (hf : Integrable (fun p => window p * kernel p * f p) μ)
    (hr : Integrable (fun p => window p * kernel p * frozen p) μ)
    (hzero : (∫ p, window p * kernel p * frozen p ∂μ) = 0)
    (hd : MemLp (fun p => weight p * (f p - frozen p)) 2 μ)
    (hk : MemLp (fun p => kernel p / weight p) 2 μ) :
    |∫ p, window p * kernel p * f p ∂μ| ≤
      Real.sqrt (∫ p, (weight p * (f p - frozen p)) ^ 2 ∂μ) *
      Real.sqrt (∫ p, (kernel p / weight p) ^ 2 ∂μ) := by
  let u := fun p => weight p * (f p - frozen p)
  let v := fun p => kernel p / weight p
  let a := fun p => window p * kernel p * f p
  let b := fun p => window p * kernel p * frozen p
  have he : (∫ p, a p ∂μ) = ∫ p, a p - b p ∂μ := by
    rw [integral_sub hf hr]
    change _ = _ - ∫ p, window p * kernel p * frozen p ∂μ
    rw [hzero, sub_zero]
  have hdom (p : X) : |a p - b p| ≤ ‖u p‖ * ‖v p‖ := by
    have hid : a p - b p = window p * (u p * v p) := by
      dsimp [a, b, u, v]
      field_simp [(hw p).ne']
    rw [hid, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (hwindow p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  change |∫ p, a p ∂μ| ≤ _
  rw [he]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono (hf.sub hr).abs (hd.norm.integrable_mul hk.norm) hdom).trans
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hu : MemLp u 2 μ := hd
  have hv : MemLp v 2 μ := hk
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hp
    (Filter.Eventually.of_forall fun p => norm_nonneg (u p))
    (Filter.Eventually.of_forall fun p => norm_nonneg (v p))
    (by simpa using hu.norm) (by simpa using hv.norm)
  change (∫ p, ‖u p‖ * ‖v p‖ ∂μ) ≤
    Real.sqrt (∫ p, u p ^ 2 ∂μ) * Real.sqrt (∫ p, v p ^ 2 ∂μ)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div] using h

/-- Each time prefix bounds the integral of the absolute signed normal flux
density. This uses the actual finite surface measure and integrates after
taking the absolute value of the momentum integral at each surface point. -/
theorem prefix_surface_flux {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsFiniteMeasure σ]
    (j : ℝ → S → ℝ) {t cap : ℝ} (ht : 0 ≤ t)
    (hi : ∀ s ∈ Icc 0 t, Integrable (j s) σ)
    (hit : IntervalIntegrable (fun s => ∫ x, |j s x| ∂σ) volume 0 t)
    (hb : ∀ s ∈ Icc 0 t, ∀ x, |j s x| ≤ cap) :
    (∫ s in 0..t, ∫ x, |j s x| ∂σ) ≤ t * (cap * σ.real univ) := by
  have h := intervalIntegral.integral_mono_on ht hit
    (intervalIntegrable_const (b := t) (a := 0) (c := cap * σ.real univ)) (fun s hs => by
      have h' := integral_mono (hi s hs).abs (integrable_const cap) (hb s hs)
      simpa [smul_eq_mul, mul_comm] using h')
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, mul_left_comm] using h

/-- Area and inventory scale in opposite ways after dividing the local
inverse-length flux bound by the chosen inventory normalization. -/
theorem relative_transport {scale A D C T t area stock load : ℝ} (hl : 0 < scale)
    (hD : 0 < D) (hA : 0 ≤ A) (hC : 0 ≤ C) (ht : 0 ≤ t) (hT : t ≤ T)
    (ha : area ≤ A * scale ^ 2) (hs : D * scale ^ 3 ≤ stock)
    (hb : load ≤ t * (C / scale * area)) :
    load / stock ≤ (T * C * A / D) / scale ^ 2 := by
  have hstock : 0 < stock := lt_of_lt_of_le (by positivity : 0 < D * scale ^ 3) hs
  have hload : load ≤ T * (C / scale * (A * scale ^ 2)) := by
    calc
      _ ≤ t * (C / scale * (A * scale ^ 2)) := hb.trans (by gcongr)
      _ ≤ _ := by gcongr
  have hcoef : 0 ≤ (T * C * A / D) / scale ^ 2 := by
    have hTT := ht.trans hT
    positivity
  apply (div_le_iff₀ hstock).mpr
  calc
    _ ≤ T * (C / scale * (A * scale ^ 2)) := hload
    _ = _ * (D * scale ^ 3) := by field_simp [hl.ne', hD.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hcoef

/-- An explicit threshold in terms of the unspecified PDE constant,
normalization and a positive user-chosen finite-pulse tolerance. -/
theorem tolerance {scale B target ratio : ℝ} (hl : 0 < scale) (ht : 0 < target)
    (h : ratio ≤ B / scale ^ 2) (hlarge : Real.sqrt (B / target) < scale) : ratio < target := by
  have hsq := (Real.sqrt_lt' hl).mp hlarge
  have hB := (div_lt_iff₀ ht).mp hsq
  exact lt_of_le_of_lt h ((div_lt_iff₀ (sq_pos_of_pos hl)).mpr (by linarith))

/-- A positive launch slope on a transition torus and a uniform derivative
variation bound give an outward flux throughout a fixed short interval.
The flux profile and its derivatives are those of the measured solution. -/
theorem initial_departure (j derivative : ℝ → ℝ) {scale slope curvature t : ℝ}
    (hl : 0 < scale) (ht : 0 ≤ t) (hc : 0 ≤ curvature)
    (hzero : j 0 = 0) (hstart : scale * derivative 0 = slope)
    (hd : ∀ x ∈ uIcc 0 t, HasDerivAt j (derivative x) x)
    (hi : IntervalIntegrable derivative volume 0 t)
    (hvar : ∀ x ∈ Icc 0 t, scale * |derivative x - derivative 0| ≤ curvature * x)
    (hshort : 2 * curvature * t ≤ slope) : t * (slope / (2 * scale)) ≤ j t := by
  have hlow (x : ℝ) (hx : x ∈ Icc 0 t) : slope / (2 * scale) ≤ derivative x := by
    apply (div_le_iff₀ (by positivity)).mpr
    have htri := mul_le_mul_of_nonneg_left (neg_le_abs (derivative x - derivative 0)) hl.le
    have hx' := mul_le_mul_of_nonneg_left hx.2 hc
    linarith only [hvar x hx, htri, hshort, hstart, hx']
  have h := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (c := slope / (2 * scale))) hi hlow
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hzero, sub_zero] at h
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h

/-- A nonnegative two-velocity distribution can have inverse-dilation
signed flux while its gross crossing flux stays exactly one. -/
theorem two_velocity_fixture {scale : ℝ} (hl : 1 ≤ scale) :
    0 ≤ 1 - 1 / scale ∧
    ((1 + 1 / scale) - (1 - 1 / scale)) / 2 = 1 / scale ∧
    ((1 + 1 / scale) + (1 - 1 / scale)) / 2 = 1 := by
  constructor
  · have hs : 0 < scale := lt_of_lt_of_le zero_lt_one hl
    exact sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith only [hl]))
  · constructor <;> ring

/-- The two wall traces have the same charged momentum laws per particle
at 0.1 keV. Their density ratio converts the gross dense wall incidence
to a two-sided SI bound for the dilute wall in W/m². -/
theorem dilute_wall_incidence {dense dilute : ℝ} (hlo : 817e9 ≤ dense)
    (hhi : dense ≤ 818e9) (hr : dense = 1.5e9 * dilute) :
    544.6 < dilute ∧ dilute < 545.4 := by constructor <;> linarith

end PlasmaLean.Design.SlowProfileTransport
