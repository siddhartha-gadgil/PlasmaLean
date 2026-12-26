/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.TiltedPulseGain
import Mathlib.Tactic

/-!
# Unequal-temperature D–T fusion and pulse gain

Ion temperatures are numerical energies in keV. For independent Maxwellians
with a common mean velocity, the relative-temperature weight on deuterium is
the triton mass divided by the sum of the ion masses. The electron pressure
can be any nonnegative contribution to the supplied total pressure.
-/

public section
noncomputable section
namespace PlasmaLean.Design.UnequalTemperatureGain

open PlasmaLean.Fusion

/-- Upper endpoint of an outward-rounded triton mass fraction. -/
@[expose] def weightCap : ℚ := 0.599616

/-- Coarse-window cap on reactivity divided by the product of ion temperatures. -/
@[expose] def rateCap : ℚ := 5.712e-22 * weightCap / (23 + weightCap)

/-- The mass bounds are in units of 10⁻²⁷ kg. -/
theorem mass_fraction_bounds {md mt : ℝ} (hd : 3.34358377 ≤ md) (hd' : md ≤ 3.34358379)
    (ht : 5.00735674 ≤ mt) (ht' : mt ≤ 5.00735677) :
    0.599615 ≤ mt / (md + mt) ∧ mt / (md + mt) ≤ weightCap := by
  have h : 0 < md + mt := by linarith
  constructor
  · apply (le_div_iff₀ h).2
    linarith
  · apply (div_le_iff₀ h).2
    norm_num [weightCap]
    linarith

private def covered (C q upper : ℚ) : ℚ → List ReactivityWindow → Prop
  | lower, [] => upper ≤ lower
  | lower, w :: ws => w.lo ≤ lower ∧ q * w.svHi ≤ C * (w.lo - 1 + q) ∧
      covered C q upper w.hi ws

private theorem covered_bound {C q upper : ℚ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (sv : ℝ → ℝ) {T : ℝ} (ws : List ReactivityWindow) (lower : ℚ)
    (hc : covered C q upper lower ws) (hlo : (lower : ℝ) ≤ T)
    (hh : ∀ w ∈ ws, w.Holds sv) (hend : T < upper) :
    (q : ℝ) * sv T ≤ (C : ℝ) * (T - 1 + q) := by
  induction ws generalizing lower with
  | nil =>
    change upper ≤ lower at hc
    have : (upper : ℝ) ≤ lower := by exact_mod_cast hc
    linarith
  | cons w ws ih =>
    obtain ⟨hl, hcap, ht⟩ := hc
    by_cases hw : T ≤ w.hi
    · have hwlo : (w.lo : ℝ) ≤ T := le_trans (by exact_mod_cast hl) hlo
      have hc' : (q : ℝ) * w.svHi ≤ (C : ℝ) * ((w.lo : ℝ) - 1 + q) := by
        exact_mod_cast hcap
      exact (mul_le_mul_of_nonneg_left (hh w (by simp) T hwlo hw).2
        (by exact_mod_cast hq)).trans (hc'.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hC)))
    · exact ih w.hi ht (le_of_not_ge hw) (fun w' hw' => hh w' (by simp [hw']))

private theorem window_envelope (sv : ℝ → ℝ) [BoschHaleDT sv] {T : ℝ}
    (hlo : 1 ≤ T) (hhi : T ≤ 100) :
    (weightCap : ℝ) * sv T ≤ (rateCap : ℝ) * (T - 1 + weightCap) := by
  by_cases he : T = 100
  · subst T
    have h := (BoschHaleDT.windows (sv := sv) ⟨80, 100, 8.363e-22, 8.927e-22⟩
      (by simp [boschHaleWindows]) 100 (by norm_num) (by norm_num)).2
    norm_num [rateCap, weightCap] at h ⊢
    linarith
  have cert : covered rateCap weightCap 100 1 boschHaleWindows := by
    norm_num [covered, boschHaleWindows, rateCap, weightCap]
  exact covered_bound (by norm_num [rateCap, weightCap]) (by norm_num [weightCap])
    sv boschHaleWindows 1 cert (by exact_mod_cast hlo)
    (BoschHaleDT.windows (sv := sv)) (by exact_mod_cast lt_of_le_of_ne hhi he)

/-- Uniform over all 61 supplied Bosch–Hale windows and both ion temperatures. -/
theorem reactivity_le_temperature_product (sv : ℝ → ℝ) [BoschHaleDT sv]
    {w x y : ℝ} (hw : 1 / 2 ≤ w) (hw' : w ≤ weightCap)
    (hx : 1 ≤ x) (hx' : x ≤ 100) (hy : 1 ≤ y) (hy' : y ≤ 100) :
    sv (w * x + (1 - w) * y) ≤ (rateCap : ℝ) * (x * y) := by
  have hq : (0 : ℝ) < weightCap := by norm_num [weightCap]
  have hq' : (weightCap : ℝ) ≤ 1 := by norm_num [weightCap]
  have hq₂ : (1 / 2 : ℝ) ≤ weightCap := by norm_num [weightCap]
  have hC : (0 : ℝ) ≤ rateCap := by norm_num [rateCap, weightCap]
  have hw₀ : 0 ≤ w := by linarith
  have hw₁ : 0 ≤ 1 - w := by linarith
  have hlo : 1 ≤ w * x + (1 - w) * y := by
    linarith only [mul_le_mul_of_nonneg_left hx hw₀, mul_le_mul_of_nonneg_left hy hw₁]
  have hhi : w * x + (1 - w) * y ≤ 100 := by
    linarith only [mul_le_mul_of_nonneg_left hx' hw₀, mul_le_mul_of_nonneg_left hy' hw₁]
  have hprod : w * x + (1 - w) * y - 1 + weightCap ≤ (weightCap : ℝ) * (x * y) := by
    linarith only [mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right (show 1 - w ≤ (weightCap : ℝ) by linarith) (sub_nonneg.mpr hy),
      mul_nonneg hq.le (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]
  apply le_of_mul_le_mul_left _ hq
  calc
    _ ≤ _ := window_envelope sv hlo hhi
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hC
    _ = _ := by ring

/-- The left side has the normalization of `TiltedPulseGain.integrated_fusion_bound`. -/
theorem local_pressure_bound (sv : ℝ → ℝ) [BoschHaleDT sv] {w x y d tr p : ℝ}
    (hw : 1 / 2 ≤ w) (hw' : w ≤ weightCap)
    (hx : 1 ≤ x) (hx' : x ≤ 100) (hy : 1 ≤ y) (hy' : y ≤ 100)
    (hd : 0 ≤ d) (ht : 0 ≤ tr) (hpress : keV * (d * x + tr * y) ≤ p) :
    16 * keV ^ 2 * (d * tr * sv (w * x + (1 - w) * y)) ≤ (4 * rateCap : ℝ) * p ^ 2 := by
  have hC : (0 : ℝ) ≤ rateCap := by norm_num [rateCap, weightCap]
  have hj : 0 ≤ keV := by norm_num [keV]
  have hpos : 0 ≤ keV * (d * x + tr * y) := by
    have : 0 ≤ x := by linarith
    have : 0 ≤ y := by linarith
    positivity
  have hrate := reactivity_le_temperature_product sv hw hw' hx hx' hy hy'
  linarith only [
    mul_le_mul_of_nonneg_left hrate (show 0 ≤ 16 * keV ^ 2 * (d * tr) by positivity),
    mul_nonneg (show 0 ≤ 4 * (rateCap : ℝ) * keV ^ 2 by positivity) (sq_nonneg (d*x-tr*y)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hpress 2)
      (show 0 ≤ 4 * (rateCap : ℝ) by positivity)]

/-- A neutral D/T/e example with populations 1,41,42 and temperatures
41,1,0.5 keV. The original common-temperature rate bound fails by a factor
greater than 22, even using just the empirical lower endpoint. The common
density unit and numerical joule-per-keV factor cancel. -/
theorem hot_minority_counterexample (sv : ℝ → ℝ) [BoschHaleDT sv] {w : ℝ}
    (hw : 0.599615 ≤ w) (hw' : w ≤ weightCap) :
    22 * (1.46e-24 * (1 * 41 + 41 * 1 + 42 * 0.5) ^ 2) <
      16 * 1 * 41 * sv (w * 41 + (1 - w) * 1) := by
  have hw'' : w ≤ 0.599616 := by convert hw' using 1; norm_num [weightCap]
  have h := (BoschHaleDT.windows (sv := sv) ⟨24, 25, 5.360e-22, 5.712e-22⟩
    (by simp [boschHaleWindows]) (w * 41 + (1 - w) * 1) (by norm_num; linarith)
    (by norm_num; linarith)).1
  norm_num at h ⊢
  linarith

/-- Charged-start, sixteen-second pressure floor in the ideal lossless case. -/
theorem sixteen_second_pressure {p : ℝ}
    (h : 24 * keV ^ 2 < fusionEnergy * 16 * ((4 * rateCap : ℝ) * p)) : 235.36 < p := by
  norm_num [fusionEnergy, keV, rateCap, weightCap] at h
  linarith only [h]

/-- Necessary pressure and reference beta at 5 T, 16 s and efficiency product 0.2. -/
theorem sixteen_second_beta {p μ β : ℝ} (hp : 0 < p) (hμ : 1.25663e-6 ≤ μ)
    (hβ : 25 * β = 2 * μ * p)
    (h : 24 * keV ^ 2 < 0.2 * fusionEnergy * 16 * ((4 * rateCap : ℝ) * p)) :
    1176.83 < p ∧ 0.00011830 < β := by
  norm_num [fusionEnergy, keV, rateCap, weightCap] at h
  have hp' : 1176.83 < p := by linarith only [h]
  exact ⟨hp', by linarith only [mul_le_mul_of_nonneg_right hμ hp.le, hp', hβ]⟩

/-- Under the billed-start and fusion-only electrical-credit rules, the
unequal-temperature 5 T beta ceiling excludes every positive net-electric goal. -/
theorem no_net_goal_below_beta {V p μ β ηHeat ηElec fusion gross draw : ℝ}
    {target start sustain : ℝ} {holds : Prop} (hTarget : 0 < target)
    (hV : 0 < V) (hp : 0 < p) (hh : 0 < ηHeat) (he : 0 ≤ ηElec)
    (hη : ηHeat * ηElec ≤ 0.2) (hμ : 1.25663e-6 ≤ μ) (hβ : 25 * β = 2 * μ * p)
    (lowBeta : β ≤ 0.00011830) (startup : 3 / 2 * p * V ≤ ηHeat * draw)
    (credit : gross ≤ ηElec * fusion)
    (cap : 16 * keV ^ 2 * fusion ≤ fusionEnergy * V * 16 * ((4 * rateCap : ℝ) * p ^ 2)) :
    ¬ (Contract.PulseGoal.netElectric target hTarget).Met holds fusion start sustain
        (gross - draw) := by
  intro met
  have hnet : target ≤ gross - draw := met.2
  have hcap : 16 * keV ^ 2 * fusion ≤ fusionEnergy * V * 16 *
      ((4 * rateCap : ℝ) * p ^ 2 + 2 * keV * p * 0) := by simpa using cap
  have h := TiltedPulseGain.positive_export_requires hV hp hh he startup credit (by linarith) hcap
  simp only [mul_zero, add_zero] at h
  have hE : 0 ≤ fusionEnergy := by norm_num [fusionEnergy, keV]
  have hC : (0 : ℝ) ≤ rateCap := by norm_num [rateCap, weightCap]
  have hl := mul_le_mul_of_nonneg_right hη
    (show 0 ≤ fusionEnergy * 16 * ((4 * rateCap : ℝ) * p) by positivity)
  apply (sixteen_second_beta hp hμ hβ _).2.not_ge lowBeta
  linarith only [h, hl]

end PlasmaLean.Design.UnequalTemperatureGain
