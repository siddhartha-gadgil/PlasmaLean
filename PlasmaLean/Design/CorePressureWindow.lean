/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrophaseDensity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The protected core throughout the 1.5-second pressure window

Energy is in keV per original D–T pair. The four rate bounds refer to the
entire accepted reaction. The manuscript derives them by positive rational
upper quadrature of the microscopic fit.
-/

public section
noncomputable section
namespace PlasmaLean.Design.CorePressureWindow

open Set

/-- The removed parents pay for the CM boost in the conditional mean daughter
energy. All four energy quantities use the same units. -/
theorem cm_boost_paid {lift pairEnergy alphaEnergy excess alphaK parentK : ℝ}
    (boost : 0 ≤ lift) (dominates : alphaEnergy ≤ pairEnergy) (positive : 0 ≤ excess)
    (ledger : parentK = excess + lift * pairEnergy) :
    alphaK + lift * alphaEnergy - parentK ≤ alphaK := by
  linarith only [mul_le_mul_of_nonneg_left dominates boost, positive, ledger]

/-- The CM momentum cap and alpha rest mass suffice for the new per-event
charged-energy ceiling. Here the energy arguments are in MeV. -/
theorem birth_energy {alphaK net : ℝ} (massShell : alphaK ≤ 165 ^ 2 / 7454)
    (budget : net ≤ alphaK) : 1000 * net < 3653 := by linarith

/-- The squared, dimensionless Maxwell energy density times energy squared
is uniformly bounded. This applies to every effective pair temperature. -/
theorem gamma_density_square {z : ℝ} (hz : 0 ≤ z) :
    4 * z ^ 3 * Real.exp (-2 * z) < 0.463 ^ 2 * Real.pi := by
  let x := 2 * z / 3 - 1
  have tangent : 2 * z / 3 ≤ Real.exp x := by
    linarith only [Real.add_one_le_exp x, show x = 2 * z / 3 - 1 from rfl]
  have cube := pow_le_pow_left₀ (show 0 ≤ 2 * z / 3 by positivity) tangent 3
  rw [← Real.exp_natCast_mul] at cube
  have weight := mul_le_mul_of_nonneg_right cube (Real.exp_pos (-2 * z)).le
  rw [← Real.exp_add] at weight
  norm_num at weight
  rw [show (3 : ℝ) * x + -(2 * z) = -3 by dsimp [x]; ring] at weight
  have low : (20.06 : ℝ) < Real.exp 3 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_natCast_mul] at h
    norm_num at h ⊢
    linarith
  have inv : Real.exp (-3) < (1 : ℝ) / 20.06 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) low
  rw [neg_mul] at *
  nlinarith only [weight, inv, Real.pi_gt_d2]

/-- Different thermal histories of the two parents produce a single relative
Gaussian with a mass-weighted mean temperature. -/
theorem relative_temperature {mD mT θD θT upper : ℝ} (d : 0 < mD) (t : 0 < mT)
    (left : θD ≤ upper) (right : θT ≤ upper) :
    (mT * θD + mD * θT) / (mD + mT) ≤ upper := by
  apply (div_le_iff₀ (by positivity : 0 < mD + mT)).mpr
  linarith only [mul_le_mul_of_nonneg_left left t.le, mul_le_mul_of_nonneg_left right d.le]

/-- The square of the Maxwell shape decreases above its maximum. Here
the variable `a` is energy divided by the largest allowed pair temperature. -/
theorem gamma_density_tail {a z : ℝ} (warm : 1.5 ≤ a) (order : a ≤ z) :
    z ^ 3 * Real.exp (-(2 * z)) ≤ a ^ 3 * Real.exp (-(2 * a)) := by
  have ha : 0 < a := by linarith
  have ratio : 1 ≤ z / a := (one_le_div ha).mpr order
  have tan : z / a ≤ Real.exp (z / a - 1) := by
    linarith only [Real.add_one_le_exp (z / a - 1)]
  have cube := pow_le_pow_left₀ (by linarith : 0 ≤ z / a) tan 3
  rw [← Real.exp_natCast_mul] at cube
  have trim : 3 * (z / a - 1) ≤ 2 * z - 2 * a := by
    have cancel : a * (z / a) = z := by field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 2 * a - 3 by linarith) (sub_nonneg.mpr ratio), cancel]
  have cmp : (z / a) ^ 3 ≤ Real.exp (2 * z - 2 * a) :=
    cube.trans (Real.exp_le_exp.mpr (by simpa using trim))
  have mult := mul_le_mul_of_nonneg_right cmp (Real.exp_pos (-(2 * z))).le
  rw [← Real.exp_add, show 2 * z - 2 * a + -(2 * z) = -(2 * a) by ring] at mult
  rw [div_pow] at mult
  calc
    z ^ 3 * Real.exp (-(2 * z)) = a ^ 3 * (z ^ 3 / a ^ 3 * Real.exp (-(2 * z))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left mult (by positivity)

/-- Before each burn threshold the energy-matched temperature remains in the
range used by the associated relative-energy quadrature. -/
theorem temperature_windows {b θ U : ℝ} (hθ : 0 ≤ θ)
    (matchE : 1.5 * (4 - b) * θ ≤ U) (ledger : U ≤ 91.7 + 3653 * b) :
    (b ≤ 0.006 → θ ≤ 19) ∧ (b ≤ 0.018 → θ ≤ 27) ∧ (b ≤ 0.033 → θ ≤ 36) := by
  refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩ <;>
    nlinarith only [matchE, ledger, hb, mul_le_mul_of_nonneg_right hb hθ]

/-- Four positive windows cannot fit in the pulse. Time is measured in seconds. -/
theorem four_windows {s u v t : ℝ}
    (one : 0.006 ≤ 0.005 * 4.10 * s)
    (two : 0.018 - 0.006 ≤ 0.005 * 5.72 * (u - s))
    (three : 0.033 - 0.018 ≤ 0.005 * 6.51 * (v - u))
    (four : 0.045 - 0.033 ≤ 0.005 * 6.82 * (t - v)) : 1.524 < t := by
  linarith

/-- From any pair of times before a threshold, its cap on burn increments
gives the same cap between consecutive crossings. The law need only be
continuous, as holds for the integrated reaction rate. -/
theorem burn_window (b : ℝ → ℝ) (hc : ContinuousOn b (Icc 0 1.5))
    (start : b 0 = 0)
    (increments : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1.5 →
      (b t ≤ 0.006 → b t - b s ≤ 0.005 * 4.10 * (t - s)) ∧
      (b t ≤ 0.018 → b t - b s ≤ 0.005 * 5.72 * (t - s)) ∧
      (b t ≤ 0.033 → b t - b s ≤ 0.005 * 6.51 * (t - s)) ∧
      (b t ≤ 0.045 → b t - b s ≤ 0.005 * 6.82 * (t - s)))
    {t : ℝ} (gate : t ∈ Icc 0 1.5) : b t < 0.045 := by
  by_contra! hit
  have cross (a x : ℝ) (ax : 0 ≤ a) (endTime : x ∈ Icc 0 1.5) (h : a ≤ b x) :
      ∃ y ∈ Icc 0 x, b y = a := by
    apply intermediate_value_Icc endTime.1 (hc.mono (Icc_subset_Icc_right endTime.2))
    exact ⟨by rwa [start], h⟩
  obtain ⟨w, hw, bw⟩ := cross 0.045 t (by norm_num) gate hit
  have wg : w ∈ Icc (0 : ℝ) 1.5 := ⟨hw.1, hw.2.trans gate.2⟩
  obtain ⟨v, hv, bv⟩ := cross 0.033 w (by norm_num) wg (by linarith)
  have vg : v ∈ Icc (0 : ℝ) 1.5 := ⟨hv.1, hv.2.trans wg.2⟩
  obtain ⟨u, hu, bu⟩ := cross 0.018 v (by norm_num) vg (by linarith)
  have ug : u ∈ Icc (0 : ℝ) 1.5 := ⟨hu.1, hu.2.trans vg.2⟩
  obtain ⟨s, hs, bs⟩ := cross 0.006 u (by norm_num) ug (by linarith)
  have h₁ := (increments 0 s (by norm_num) hs.1 (hs.2.trans ug.2)).1 bs.le
  have h₂ := (increments s u hs.1 hs.2 ug.2).2.1 bu.le
  have h₃ := (increments u v hu.1 hu.2 vg.2).2.2.1 bv.le
  have h₄ := (increments v w hv.1 hv.2 wg.2).2.2.2 bw.le
  rw [bs, start] at h₁
  rw [bu, bs] at h₂
  rw [bv, bu] at h₃
  rw [bw, bv] at h₄
  have late := four_windows (by linarith only [h₁]) h₂ h₃ h₄
  linarith only [late, wg.2]

/-- At every gate time there is ample room on both sides of a cold-to-shell
positive interpolation at the wall count of the N392 construction. -/
theorem pressure_window {b U D p : ℝ} (burn : b < 0.045) (floorU : 90 ≤ U)
    (capU : U ≤ 91.7 + 3653 * b) (positive : 0 ≤ D) (defect : D ≤ U / 2)
    (pressure : p = (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 * (U - D)) :
    240000 < p ∧ p < 1368000 := by constructor <;> linarith

/-- The same cold and shell endpoints work throughout the trajectory. For
an absolutely continuous input pressure the weight is absolutely continuous. -/
theorem interpolation {p low high : ℝ} (target : p ∈ Ioo 240000 1368000)
    (cold : low ≤ 2 * 4.4e22 * (8 * 1.602176634e-19))
    (shell : 1.4e6 ≤ high) :
    ∃ weight ∈ Ioo (0 : ℝ) 1, (1 - weight) * low + weight * high = p := by
  have less : low < p := by linarith only [target.1, cold]
  have more : p < high := by linarith only [target.2, shell]
  have denom : 0 < high - low := by linarith
  refine ⟨(p - low) / (high - low), ⟨div_pos (sub_pos.mpr less) denom, ?_⟩, ?_⟩
  · apply (div_lt_iff₀ denom).mpr
    linarith
  · field_simp
    ring

end PlasmaLean.Design.CorePressureWindow
