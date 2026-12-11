/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HotPressureControl
import Mathlib.Tactic

/-! # Physical interior crossings of the scalar pressure response -/

public section
namespace PlasmaLean.Design.InteriorPressureCrossing

open Set MeasureTheory
open scoped Topology

/-- The positive common parent multiplier calibrates their actual bilinear
reaction pressure to a preassigned positive crossing slope. -/
theorem parent_calibration {R slope : ℝ} (hr : 0 < R) (hs : 0 < slope) :
    0 < Real.sqrt (slope / R) ∧ Real.sqrt (slope / R) ^ 2 * R = slope := by
  constructor
  · exact Real.sqrt_pos.2 (div_pos hs hr)
  · rw [Real.sq_sqrt (div_pos hs hr).le, div_mul_cancel₀ _ hr.ne']

/-- A common accepted-pair measure, also after disintegration at a daughter
momentum, preserves pointwise domination of the two incident laws. -/
theorem daughter_envelope {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g F G : X → ℝ) {a b : ℝ}
    (input : ∀ᵐ x ∂μ, |f x| ≤ a * F x ∧ |g x| ≤ b * G x)
    (actual : Integrable (fun x => f x * g x) μ)
    (reference : Integrable (fun x => F x * G x) μ) :
    |∫ x, f x * g x ∂μ| ≤ a * b * ∫ x, F x * G x ∂μ := by
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae actual.abs (reference.const_mul (a * b))
  filter_upwards [input] with x hx
  change |f x * g x| ≤ a * b * (F x * G x)
  rw [abs_mul]
  have h := mul_le_mul hx.1 hx.2 (abs_nonneg (g x)) ((abs_nonneg _).trans hx.1)
  linarith only [h]

/-- A strict floor relative to an integrable momentum envelope survives a
short backward segment if the source norm times its length consumes at most half. -/
theorem backward_floor {initial current W ε rate interval : ℝ} (weight : 0 ≤ W)
    (floor : ε * W ≤ initial) (variation : |current - initial| ≤ rate * interval * W)
    (length : rate * interval ≤ ε / 2) : (ε / 2) * W ≤ current := by
  have bound := mul_le_mul_of_nonneg_right length weight
  linarith only [floor, (abs_le.mp variation).1, bound]

/-- The actual clock derivative gives strict margins on both sides of
the crossing, without a finite-difference approximation to its slope. -/
theorem two_sided_gap {D V : ℝ → ℝ} {a s b k : ℝ}
    (center : s ∈ Icc a b) (zero : D s = 0)
    (deriv : ∀ t ∈ Icc a b, HasDerivAt D (V t) t)
    (slope : ∀ t ∈ Icc a b, V t ≤ -k) :
    (∀ t ∈ Icc a s, k * (s - t) ≤ D t) ∧
    (∀ t ∈ Icc s b, D t ≤ -k * (t - s)) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => D u + k * u) (V t + k) t := by
    simpa only [mul_one] using (deriv t ht).fun_add ((hasDerivAt_id' t).const_mul k)
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => show V t + k ≤ 0 by linarith [slope t (interior_subset ht)])
  constructor
  · intro t ht
    have h := mono (show t ∈ Icc a b from ⟨ht.1, ht.2.trans center.2⟩) center ht.2
    change D s + k * s ≤ D t + k * t at h
    linarith only [h, zero]
  · intro t ht
    have h := mono center (show t ∈ Icc a b from ⟨center.1.trans ht.1, ht.2⟩) ht.1
    change D t + k * t ≤ D s + k * s at h
    linarith only [h, zero]

/-- If the crossing time itself labels the family, differentiation of its
zero along the diagonal determines the transverse label derivative exactly. -/
theorem label_transversality {D : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {s k : ℝ}
    (diff : HasFDerivAt D L (s, s)) (diagonal : ∀ᶠ u in 𝓝 s, D (u, u) = 0)
    (timeSlope : L (1, 0) ≤ -k) : k ≤ L (0, 1) := by
  have idpair := (hasDerivAt_id' s).prodMk (hasDerivAt_id' s)
  have chain := diff.comp_hasDerivAt_of_eq s idpair rfl
  have hc : HasDerivAt (fun u => D (u, u)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq diagonal
  have sum : L (1, 1) = 0 := chain.unique hc
  rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp, map_add] at sum
  linarith

/-- Both the orbit comparison and the real spatial solution start with the
same pressure acceleration exactly when the radial streaming correction
vanishes at zero instantaneous BGK response. -/
theorem spatial_acceleration {D ν₁ localRate common lap target : ℝ}
    (crossing : D = 0) (comparison : common + localRate * D = target) :
    common + ν₁ * D + lap = target ↔ lap = 0 := by
  subst D
  simp only [mul_zero, add_zero] at comparison ⊢
  rw [comparison]
  constructor <;> intro h <;> linarith

/-- Two protected zones with clocks separated by a positive time gap force
an interior spatial zero at the middle time. Even errors smaller than half
the transversality margin at the two readings preserve the conclusion. -/
theorem spatial_zero_between_zones {reading : ℝ → ℝ} {early late error : ℝ}
    (cont : ContinuousOn reading (Icc (0 : ℝ) 1))
    (left : reading 0 ≤ -1000 * ((early + late) / 2 - early) + error)
    (right : 1000 * (late - (early + late) / 2) - error ≤ reading 1)
    (margin : error < 500 * (late - early)) :
    ∃ x ∈ Ioo (0 : ℝ) 1, reading x = 0 := by
  have neg : reading 0 < 0 := by linarith
  have pos : 0 < reading 1 := by linarith
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) cont
    (show (0 : ℝ) ∈ Icc (reading 0) (reading 1) from ⟨neg.le, pos.le⟩)
  have h0 : x ≠ 0 := by rintro rfl; exact neg.ne eq
  have h1 : x ≠ 1 := by rintro rfl; exact pos.ne' eq
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h1⟩, eq⟩

/-- On a spacelike sheet the two exact rational kernels separate their odd
parts; these vanish on radial sheet densities before taking any limit. -/
theorem tilted_kernels {σ u : ℝ} (regular : 1 - σ * u ≠ 0) :
    1 / (1 - σ * u) = 1 + σ * u + σ ^ 2 * u ^ 2 / (1 - σ * u) ∧
    u / (1 - σ * u) = u + σ * u ^ 2 / (1 - σ * u) := by
  constructor
  · field_simp
    ring
  · have identity : u * (1 - σ * u) + σ * u ^ 2 = u := by ring
    calc
      u / (1 - σ * u) = (u * (1 - σ * u) + σ * u ^ 2) / (1 - σ * u) :=
        congrArg (fun a : ℝ => a / (1 - σ * u)) identity.symm
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ regular]

/-- The radial matched-sheet ODE selects rate one in the tilted scalar
equation, although the raw untilted pressure response vanishes. -/
theorem tilted_rate_one {σ y P Q y' : ℝ} (tilted : σ ≠ 0) (reserve : P ≠ y)
    (profile : y' = Q + P - y) :
    σ ^ 2 * (P - y) ≠ 0 ∧ (σ ^ 2 * (y' - Q)) / (σ ^ 2 * (P - y)) = 1 := by
  have nonzero := mul_ne_zero (pow_ne_zero 2 tilted) (sub_ne_zero.mpr reserve)
  constructor
  · exact nonzero
  · rw [profile, show Q + P - y - Q = P - y by ring, div_self nonzero]

/-- A separately calibrated charge-speed sheet profile sets the first
real-time current derivative to zero at the selected positive rate. -/
theorem tilted_current_response {σ c c' Q P : ℝ} (calibrated : c' = Q + P - c) :
    σ * (Q + (P - c) - c') = 0 := by rw [calibrated]; ring

/-- In the straightened kinetic system the actual pressure derivative is
the target derivative wherever the tilted response is regular. -/
theorem tilted_tracking {source streaming gain h' : ℝ} (regular : gain ≠ 0) :
    source - streaming + ((h' - source + streaming) / gain) * gain = h' := by
  rw [div_mul_cancel₀ _ regular]
  ring

end PlasmaLean.Design.InteriorPressureCrossing
