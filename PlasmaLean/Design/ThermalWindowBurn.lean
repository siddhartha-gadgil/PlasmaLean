/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Fuel depletion with a broad thermal launch

A positive angularly averaged microscopic kernel needs to hold only between
two radial speed windows. Total events bound the number of either species
lost out of its own initially useful band. The temperature distribution can
then evolve freely under the homogeneous binary reaction losses.
-/

public section
namespace PlasmaLean.Design.ThermalWindowBurn

open Set

/-- At any instant on a homogeneous isotropic core, velocity reversal
cancels the signed normal flux of particles or energy. The weight may be
the evolving spectrum times any even function of momentum, including the
relativistic kinetic energy. -/
theorem thermal_flux_zero {M : Type*} [AddGroup M] [MeasurableSpace M] [MeasurableNeg M]
    (ν : MeasureTheory.Measure M) [MeasureTheory.Measure.IsNegInvariant ν]
    (weight normalSpeed : M → ℝ) (hweight : ∀ q, weight (-q) = weight q)
    (hspeed : ∀ q, normalSpeed (-q) = -normalSpeed q) :
    ∫ q, weight q * normalSpeed q ∂ν = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun q => weight q * normalSpeed q) ν
  simp only [hweight, hspeed, mul_neg, MeasureTheory.integral_neg] at h
  linarith only [h]

/-- The angle of two independent isotropic directions has uniform cosine.
For speeds a,b in units of a million metres per second, this is the normalized
measure of angles giving a relative speed between 1.56 and 1.78, if that
interval is inside the available relative-speed interval. -/
theorem angular_measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : a ≤ 1.45) (hB : b ≤ 1.45) :
    0.087 < (1.78 ^ 2 - 1.56 ^ 2) / (4 * a * b) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul hA hB hb.le (by norm_num)
  linarith only [h]

/-- Lower rate in SI units from a common angle interval and a microscopic
cross-section floor expressed in square metres. -/
theorem rate_floor {fraction speed cross rate : ℝ} (hf : 0.087 ≤ fraction)
    (hs : 1.55e6 ≤ speed) (hc : 0.12e-28 ≤ cross)
    (hr : fraction * speed * cross ≤ rate) : 1.6e-24 < rate := by
  have h₁ : (0.087 : ℝ) * 1.55e6 ≤ fraction * speed := by gcongr
  have h₂ : (0.087 : ℝ) * 1.55e6 * 0.12e-28 ≤ fraction * speed * cross := by gcongr
  linarith only [hr, h₂]

/-- If the total consumed fraction at T is at most y, at every earlier time
each useful band retains at least f-y. Integrating the resulting rate rules
out such a small consumption whenever the declared exposure exceeds y. -/
theorem finite_burn {b : ℝ → ℝ} {f k y T : ℝ} (hT : 0 < T) (hk : 0 ≤ k)
    (hy : y ≤ f) (hb : b 0 = 0) (hcont : ContinuousOn b (Icc 0 T))
    (hd : DifferentiableOn ℝ b (Ioo 0 T)) (hmono : MonotoneOn b (Icc 0 T))
    (rate : ∀ s ∈ Ioo 0 T, b s ≤ f → k * (f - b s) ^ 2 ≤ deriv b s)
    (exposure : y < T * (k * (f - y) ^ 2)) : y < b T := by
  by_contra! hlow
  obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope b hT hcont hd
  have hbs := (hmono ⟨hs.1.le, hs.2.le⟩ ⟨hT.le, le_rfl⟩ hs.2.le).trans hlow
  have hr := rate s hs (hbs.trans hy)
  have hsquare := pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left hbs f) 2
  rw [heq, hb, sub_zero, sub_zero] at hr
  have h := (le_div_iff₀ hT).mp ((mul_le_mul_of_nonneg_left hsquare hk).trans hr)
  linarith only [exposure, h, hlow]

/-- A broad thermal witness needs a finite production interval even if other
particles preferentially consume the useful part of either distribution. -/
theorem twenty_thousand_seconds {b : ℝ → ℝ} (hb : b 0 = 0)
    (hcont : ContinuousOn b (Icc 0 20000)) (hd : DifferentiableOn ℝ b (Ioo 0 20000))
    (hmono : MonotoneOn b (Icc 0 20000))
    (rate : ∀ s ∈ Ioo 0 20000, b s ≤ 0.2 → 5e19 * 1.6e-24 * (0.2 - b s) ^ 2 ≤ deriv b s) :
    0.04 < b 20000 :=
  finite_burn (by norm_num) (by norm_num) (by norm_num) hb hcont hd hmono rate (by norm_num)

/-- Eventual credited neutron energy and the entire charged-start ledger,
in keV per initially loaded D–T pair. The fraction of the reacting plateau,
energy collection and converter efficiency are independent inputs. -/
theorem thermal_electric_margin {gross draw burn core collect convert : ℝ}
    (hb : 0.04 ≤ burn) (hv : 0.95 ≤ core) (hc : 0.95 ≤ collect) (he : 0.4 ≤ convert)
    (hcredit : core * burn * 12000 * collect * convert ≤ gross) (hdraw : draw ≤ 127) :
    46 < gross - draw := by
  have h : (0.95 : ℝ) * 0.04 * 12000 * 0.95 * 0.4 ≤
      core * burn * 12000 * collect * convert := by gcongr
  linarith only [h, hcredit, hdraw]

/-- Through the first four percent burn, the surviving fuel keeps a pressure
temperature above 10 keV if its initial pressure moment is at least 18 keV
per ion in half-trace units and each lost ion contributes at most 60 keV.
Remaining density is normalized to the initially loaded fuel density. -/
theorem hot_survivors {b halfTrace temp : ℝ} (hy : b ≤ 0.04)
    (hkeep : 18 - 60 * b ≤ halfTrace) (ht : 3 * temp * (1 - b) = 2 * halfTrace) :
    10 < temp := by
  by_contra! hlow
  have h := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 1 - b by linarith)
  linarith only [hkeep, ht, h, hy]

/-- The hotter broad-spectrum initial distribution costs at most 77 keV
per pair of fuel ions, including two electrons. At 50 percent heating
efficiency and 5 keV of other electrical use the draw is at most 159 keV. -/
theorem hot_electric_margin {gross draw burn core collect convert : ℝ}
    (hb : 0.04 ≤ burn) (hv : 0.95 ≤ core) (hc : 0.95 ≤ collect) (he : 0.4 ≤ convert)
    (hcredit : core * burn * 12000 * collect * convert ≤ gross) (hdraw : draw ≤ 159) :
    14 < gross - draw := by
  have h : (0.95 : ℝ) * 0.04 * 12000 * 0.95 * 0.4 ≤
      core * burn * 12000 * collect * convert := by gcongr
  linarith only [h, hcredit, hdraw]

end PlasmaLean.Design.ThermalWindowBurn
