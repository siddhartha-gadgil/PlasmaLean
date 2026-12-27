/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEntropyFlux
import PlasmaLean.Theory.Transport.RelativeEntropyCoercive
import Mathlib.Tactic.Linarith

/-! # Weighted bulk moments from relative entropy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory PlasmaLean.Transport.RelativeEntropy

/-- Apply entropy duality with the sign of the deviation. -/
theorem moment_point {f m w r : ℝ} (hf : 0 ≤ f) (hm : 0 < m) (hw : 0 ≤ w)
    (pr : 0 < r) (hr : r ≤ 1) :
    r * (w * |f - m|) ≤ entropy f m + r^2 / 2 * (Real.exp w * w^2 * m) := by
  have z := mul_nonneg pr.le hw
  have q := div_nonneg (sq_nonneg (r*w)) (show (0:ℝ) ≤ 2 by norm_num)
  rcases le_total m f with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have e := (exp_sub_one_sub_le_of_nonneg z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_left hw hr)) q)
    linarith only [dual hf hm (r*w),mul_le_mul_of_nonneg_right e hm.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have e := exp_sub_one_sub_le_of_nonpos (neg_nonpos.mpr z)
    rw [neg_sq] at e
    have a := e.trans (le_mul_of_one_le_left q (Real.one_le_exp_iff.mpr hw))
    linarith only [dual hf hm (-(r*w)),mul_le_mul_of_nonneg_right a hm.le]

/-- The bulk estimate requires only measurability of the weighted deviation
in addition to integrability of the entropy and the bath moment. -/
theorem moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {f m w : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 < m x) (hw : ∀ x, 0 ≤ w x)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => Real.exp (w x) * (w x)^2 * m x) μ)
    (hd : AEStronglyMeasurable (fun x => w x * |f x - m x|) μ)
    {r : ℝ} (pr : 0 < r) (hr : r ≤ 1) :
    r * (∫ x, w x * |f x - m x| ∂μ) ≤
      (∫ x, entropy (f x) (m x) ∂μ) + r^2 / 2 * (∫ x, Real.exp (w x) * (w x)^2 * m x ∂μ) := by
  have upper := he.add (hb.const_mul (r^2 / 2))
  have b := fun x => moment_point (hf x) (hm x) (hw x) pr hr
  have lo := upper.mono_nonneg (hd.const_mul r)
    (Filter.Eventually.of_forall fun x => mul_nonneg pr.le (mul_nonneg (hw x) (abs_nonneg _)))
    (Filter.Eventually.of_forall b)
  rw [← integral_const_mul,← integral_const_mul,← integral_add he (hb.const_mul (r^2 / 2))]
  exact integral_mono lo upper b

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
