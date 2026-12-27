/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Relative entropy and the outgoing boundary flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory

/-- Relative entropy density, including the vacuum value at zero. -/
def entropy (f m : ℝ) := f * Real.log (f/m) - f + m

theorem dual {f m : ℝ} (hf : 0 ≤ f) (hm : 0 < m) (r : ℝ) :
    r*f ≤ entropy f m + (Real.exp r - 1)*m := by
  unfold entropy
  rcases hf.eq_or_lt with z|p
  · subst f
    linarith only [mul_pos (Real.exp_pos r) hm]
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos r) (div_pos p hm))
  rw [Real.log_div (Real.exp_pos r).ne' (div_pos p hm).ne',Real.log_exp] at h
  have k := mul_le_mul_of_nonneg_right h p.le
  rw [sub_mul (_ / _),show Real.exp r / (f / m) * f = Real.exp r * m by field_simp] at k
  linarith only [k]

/-- The measure may include the absolute normal velocity and surface area.
The free scalar shift bounds a weighted flux in terms of the particle flux
and the corresponding exponential moment of the bath. -/
theorem flux {X : Type*} [MeasurableSpace X] {μ : Measure X} {f m w : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 < m x)
    (he : Integrable (fun x => entropy (f x) (m x) - m x) μ)
    (hw : Integrable (fun x => w x * f x) μ) (hi : Integrable f μ)
    (hb : Integrable (fun x => Real.exp (w x) * m x) μ) (a : ℝ) :
    (∫ x, w x * f x ∂μ) - a * (∫ x, f x ∂μ) -
      Real.exp (-a) * (∫ x, Real.exp (w x) * m x ∂μ) ≤
      ∫ x, entropy (f x) (m x) - m x ∂μ := by
  have hsub : Integrable (fun x => w x * f x - a * f x) μ := hw.sub (hi.const_mul a)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub hw (hi.const_mul a),
    ← integral_sub hsub (hb.const_mul (Real.exp (-a)))]
  refine integral_mono (hsub.sub (hb.const_mul (Real.exp (-a)))) he ?_
  intro x
  have h := dual (hf x) (hm x) (w x + -a)
  rw [Real.exp_add] at h
  linarith only [h]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
