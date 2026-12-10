/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallSize
public import PlasmaLean.Design.UnequalTemperatureGain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stored thermal energy in the outer marked shaped-wall core

The circular comparison tube is in physical metres at the four-metre scale.
The repeat bound comes directly from nonnegativity of the actual wall at
the rational phase used in the original enclosure. Volume is the heated
core volume used by the charged-start energy ledger.
-/

public section
namespace PlasmaLean.Design.ShapedWallStartup

/-- Combine the wall-mode enclosure with the inner circular comparison tube
of the weakly shaped hot core. The lower volume is in cubic metres. -/
theorem marked_volume {ε h k radius V : ℝ} (hε : 0 < ε) (hh : h ≤ 110664958)
    (hk : k ≤ -140657966128602994357) (wall : 0 ≤ 1 + ε * h + ε ^ 2 * k)
    (hr : 0.5216 ≤ radius)
    (inner : 2 * Real.pi ^ 2 * (4 * (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ)) *
      (0.999 * 4 * radius) ^ 2 ≤ V) : 3.47e11 < V := by
  have hn := ShapedWallSize.nominal_point_repeats hε hh hk wall
  have hc : (1013916310 : ℝ) ≤ (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ) := by exact_mod_cast hn
  have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hrad : (0.999 * 4 * 0.5216 : ℝ) ≤ 0.999 * 4 * radius := by linarith
  calc
    3.47e11 < 2 * (3.1415 : ℝ) ^ 2 * (4 * 1013916310) * (0.999 * 4 * 0.5216) ^ 2 := by
      norm_num
    _ ≤ _ := (show _ ≤ 2 * Real.pi ^ 2 * (4 * (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ)) *
        (0.999 * 4 * radius) ^ 2 by gcongr).trans inner

/-- At the common-temperature positive-export pressure floor of N-239 the
charged initial thermal stock on this core exceeds 24.35 petajoules. -/
theorem stored_energy {V p startup : ℝ} (hV : 3.47e11 < V) (hp : 46792.65 < p)
    (hpaid : 3 / 2 * p * V ≤ startup) : 2.435e16 < startup := by
  have h := mul_lt_mul_of_pos_right hp (show 0 < V by linarith)
  linarith only [h, hV, hpaid]

/-- Separate thermal species temperatures reduce the minimum startup stock.
The broad unequal-temperature exclusion still costs over 0.6125 PJ on this
core if the initial thermal energy is fully charged to the pulse. -/
theorem unequal_stored_energy {V p startup : ℝ} (hV : 3.47e11 < V) (hp : 1176.83 < p)
    (hpaid : 3 / 2 * p * V ≤ startup) : 6.125e14 < startup := by
  have h := mul_lt_mul_of_pos_right hp (show 0 < V by linarith)
  linarith only [h, hV, hpaid]

open MeasureTheory Fusion

/-- Integrate separate rate ceilings inside and outside the region where
species temperatures may differ. The measure can be physical space-time. -/
theorem mixed_rate_integral {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s) (rate : X → ℝ)
    (hr : Integrable rate ν) {base extra : ℝ}
    (bound : ∀ᵐ x ∂ν, rate x ≤ base + s.indicator (fun _ => extra) x) :
    ∫ x, rate x ∂ν ≤ ν.real Set.univ * base + ν.real s * extra := by
  have hi : Integrable (s.indicator (fun _ : X => extra)) ν :=
    (integrable_const extra).indicator hs
  have h := integral_mono_ae hr ((integrable_const base).add hi) bound
  simpa only [Pi.add_apply, integral_add (integrable_const base) hi,
    integral_indicator hs, setIntegral_const, integral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply_univ] using h

/-- If at most one percent of space-time needs the unequal-temperature
ceiling, positive net export under the 16 s ledger still exceeds 33.72 kPa.
Here f is the volume-time fraction and the other regions use N-239. -/
theorem one_percent_pressure {p f : ℝ} (hp : 0 ≤ p) (hf : f ≤ 0.01)
    (necessary : 24 * keV ^ 2 < 0.2 * fusionEnergy * 16 *
      (((1 - f) * 1.46e-24 + f * (4 * UnequalTemperatureGain.rateCap : ℝ)) * p)) :
    33720 < p := by
  norm_num [fusionEnergy, keV, UnequalTemperatureGain.rateCap,
    UnequalTemperatureGain.weightCap] at necessary
  linarith only [necessary, mul_le_mul_of_nonneg_right hf hp]

/-- Positive export with common local temperatures requires a pressure-time
exposure in pascal seconds, for any burn duration in the same startup ledger. -/
theorem common_exposure {p t : ℝ}
    (h : 24 * keV ^ 2 < 0.2 * fusionEnergy * t * (1.46e-24 * p)) :
    748682.4 < p * t := by
  norm_num [keV, fusionEnergy] at h
  linarith only [h]

/-- Broad separate-temperature pressure-time threshold, in pascal seconds. -/
theorem unequal_exposure {p t : ℝ}
    (h : 24 * keV ^ 2 < 0.2 * fusionEnergy * t * ((4 * UnequalTemperatureGain.rateCap : ℝ) * p)) :
    18829.28 < p * t := by
  norm_num [keV, fusionEnergy, UnequalTemperatureGain.rateCap,
    UnequalTemperatureGain.weightCap] at h
  linarith only [h]

/-- A pressure-time requirement, the small-current ideal instability cone
and a certified liner duration must all admit the same time. The liner
condition here is sufficient and is an explicit input. -/
theorem common_duration_window {p t exposure length cap field C reserve : ℝ}
    (hL : 0 < length) (hC : 0 < C) (ht : 0 ≤ t) (hcap : 0 ≤ cap * field)
    (gain : exposure < p * t) (current : p * length ≤ cap * field)
    (liner : C * t ≤ reserve) :
    exposure * length * C < cap * field * reserve := by
  calc
    exposure * length * C < (p * t) * length * C := by gcongr
    _ = (p * length * t) * C := by ring
    _ ≤ (cap * field * t) * C := by gcongr
    _ = cap * field * (C * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left liner hcap

end PlasmaLean.Design.ShapedWallStartup
