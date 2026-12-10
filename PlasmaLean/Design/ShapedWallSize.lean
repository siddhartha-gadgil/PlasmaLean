/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# A necessary aspect ratio of the N-220 radial wall

Use normalized angular and axial measure on one cell. A nonnegative radius of
mean one has every real cosine coefficient at most two. At indices (-1,21)
the first packet vanishes and the second packet has a large positive coefficient.
The mode identification and its rational enclosure come from the exact wall replay.
The per-cell axial period is 2π in units of the reference minor radius, so the
repeat count is also the ratio of major to reference minor radius.
-/

public section
namespace PlasmaLean.Design.ShapedWallSize

open MeasureTheory

/-- Pairing a nonnegative radius with a cosine costs at most its mean. Using the
real Fourier convention, the integral of a distinct cosine squared is one half. -/
theorem mode_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) (radius phase : X → ℝ)
    (hr : Integrable radius ν) (hp : ∀ᵐ x ∂ν, 0 ≤ radius x)
    (hc : Integrable (fun x => radius x * Real.cos (phase x)) ν)
    {mean coeff : ℝ} (hm : (∫ x, radius x ∂ν) = mean)
    (hcoeff : (∫ x, radius x * Real.cos (phase x) ∂ν) = coeff / 2) :
    coeff ≤ 2 * mean := by
  have h := integral_mono_ae hc hr (hp.mono fun x hx =>
    show radius x * Real.cos (phase x) ≤ radius x from
      (mul_le_mul_of_nonneg_left (Real.cos_le_one (phase x)) hx).trans_eq (mul_one _))
  linarith only [h, hm, hcoeff]

/-- A unique second-order Fourier mode of strength A forces a lower bound on the
number of repeats whenever the radius is nonnegative. An independently specified
positive minimum radius would strengthen the bound by subtracting it from the mean. -/
theorem repeat_lower_bound {ε A L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hmode : ε ^ 2 * A ≤ 2) :
    A * L / 2 ≤ (⌈L / ε ^ 2⌉₊ : ℝ) := by
  have ha : A ≤ 2 / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).2 (by linarith only [hmode])
  calc
    A * L / 2 ≤ (2 / ε ^ 2) * L / 2 := by gcongr
    _ = L / ε ^ 2 := by ring
    _ ≤ _ := Nat.le_ceil _

/-- Exact lower endpoint of the outward-rounded real cosine amplitude of k at
angular index -1 and positive axial frequency 21. -/
def modeLower : ℚ := 5980552868617083604693989464520890 / 2 ^ 48

/-- Necessary repeat count for every positive member of this particular wall family.
The value of ε can lie outside the perturbative range used for the KAM argument. -/
theorem nominal_repeats {ε A : ℝ} (hε : 0 < ε) (hA : (modeLower : ℝ) ≤ A)
    (hmode : ε ^ 2 * A ≤ 2) :
    77296835 ≤ ⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ := by
  have hb := repeat_lower_bound hε (by norm_num : 0 ≤ (1 / 2 ^ 37 : ℝ)) hmode
  have hnum : (77296834 : ℝ) < (modeLower : ℝ) * (1 / 2 ^ 37) / 2 := by
    norm_num [modeLower]
  have hscale := mul_le_mul_of_nonneg_right hA (by norm_num : 0 ≤ (1 / 2 ^ 37 : ℝ))
  have hN : (77296834 : ℝ) < (⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ : ℝ) := by
    linarith only [hnum, hscale, hb]
  exact_mod_cast hN

/-- Radial integration of the Euclidean bent-tube Jacobian at a fixed angle.
The bend factor at the outer radius x is 1 + q*x. -/
noncomputable def radialVolume (q x : ℝ) : ℝ := x ^ 2 / 2 + q * x ^ 3 / 3

/-- A supporting affine function at radius one, including the inner side of the bend
where the radial volume density need not be globally convex. -/
theorem radialVolume_tangent {q x : ℝ} (hq : -(1 / 4 : ℝ) ≤ q) (hchart : 0 ≤ 1 + q * x) :
    radialVolume q 1 + (1 + q) * (x - 1) ≤ radialVolume q x := by
  have hc : 0 ≤ 1 / 2 + q * (x + 2) / 3 := by linarith only [hq, hchart]
  unfold radialVolume
  nlinarith only [mul_nonneg (sq_nonneg (x - 1)) hc]

/-- In an axially normalized cell, the mean radius is one at each poloidal angle.
Thus the physical volume is bounded below by that of the circular reference after
integrating over the poloidal angles. No uniform positive core radius is needed. -/
theorem radialVolume_average {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (r : X → ℝ) (hr : Integrable r ν) {q : ℝ}
    (hq : -(1 / 4 : ℝ) ≤ q) (hchart : ∀ᵐ x ∂ν, 0 ≤ 1 + q * r x)
    (havg : (∫ x, r x ∂ν) = 1) (hv : Integrable (fun x => radialVolume q (r x)) ν) :
    radialVolume q 1 ≤ ∫ x, radialVolume q (r x) ∂ν := by
  have hdiff : Integrable (fun x => r x - 1) ν := hr.sub (integrable_const 1)
  have hl := integral_mono_ae ((integrable_const (radialVolume q 1)).add
    (hdiff.const_mul (1 + q))) hv
    (hchart.mono fun x hx => show radialVolume q 1 + (1 + q) * (r x - 1) ≤ _ from
      radialVolume_tangent hq hx)
  have hone : ν.real Set.univ = 1 := by simp [Measure.real]
  simpa only [Pi.add_apply, integral_add (integrable_const _) (hdiff.const_mul _),
    integral_const_mul, integral_sub hr (integrable_const 1), integral_const, hone,
    smul_eq_mul, one_mul, havg, sub_self, mul_zero, add_zero] using hl

/-- A pulse charging initial hot-plasma energy to startup needs this much energy
even if none is spent during the flat top. Here the volume and hot fraction refer
to the actual full device, and p is a nonrelativistic thermal pressure floor. -/
theorem thermal_startup_floor {n ℓ fraction p volume hot startup : ℝ}
    (hn : 0 ≤ fraction) (hp : 0 ≤ p)
    (hv : 2 * Real.pi ^ 2 * n * ℓ ^ 3 ≤ volume) (hhot : fraction * volume ≤ hot)
    (hs : 3 / 2 * p * hot ≤ startup) :
    3 * Real.pi ^ 2 * n * ℓ ^ 3 * fraction * p ≤ startup := by
  have h1 := mul_le_mul_of_nonneg_left hv hn
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hhot) hp
  linarith only [h2, hs]

/-- One measured phase can rule out a range of amplitudes independent of any magnetic
assumptions. H and K are rigorous upper endpoints of the wall functions at that phase. -/
theorem point_cutoff {ε h k H K Y : ℝ} (hε : 0 < ε) (hY : 0 < Y) (hH : 0 ≤ H)
    (hh : h ≤ H) (hk : k ≤ K) (hR : 0 ≤ 1 + ε * h + ε ^ 2 * k)
    (hroot : Y ^ 2 + H * Y + K < 0) : ε < 1 / Y := by
  by_contra! h
  have hy : 1 ≤ ε * Y := (div_le_iff₀ hY).mp h
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hy 2
  have hlin := mul_le_mul_of_nonneg_left hy (mul_nonneg hH hε.le)
  have h1 := mul_le_mul_of_nonneg_left hh hε.le
  have h2 := mul_le_mul_of_nonneg_left hk (sq_nonneg ε)
  have hn := mul_neg_of_neg_of_pos hroot (sq_pos_of_pos hε)
  nlinarith only [hR, hsq, hlin, h1, h2, hn]

/-- At the rational half-angle point tan(θ/2)=1/19, tan(s/2)=85/79, the finite
wall replay encloses h and k as below. Positivity forces over one billion cells. -/
theorem nominal_point_repeats {ε h k : ℝ} (hε : 0 < ε) (hh : h ≤ 110664958)
    (hk : k ≤ -140657966128602994357) (hR : 0 ≤ 1 + ε * h + ε ^ 2 * k) :
    1013916310 ≤ ⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ := by
  have h := point_cutoff hε (by norm_num : (0 : ℝ) < 11804727715)
    (by norm_num) hh hk hR (by norm_num)
  have hprod := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 11804727715)).mp h
  have hs := pow_le_pow_left₀ (mul_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 11804727715)) hprod.le 2
  have he : ε ^ 2 * (2 * 11804727715 ^ 2) ≤ 2 := by nlinarith only [hs]
  have hn := repeat_lower_bound hε (by norm_num : 0 ≤ (1 / 2 ^ 37 : ℝ)) he
  have hnum : (1013916309 : ℝ) < (2 * 11804727715 ^ 2) * (1 / 2 ^ 37) / 2 := by norm_num
  exact_mod_cast hnum.trans_le hn

end PlasmaLean.Design.ShapedWallSize
