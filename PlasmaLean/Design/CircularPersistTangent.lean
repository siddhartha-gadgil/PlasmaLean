/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistExact

/-! # Uniform tangent bounds with a quarter lower bound on angular speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open RotationSeries PlasmaLean.Circular.CoilControl.Newton Metric

theorem tangent_bounds {H I : ℝ → ℝ} {N : ℝ} (h : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (i : ∀ t, |deriv I t| ≤ N) :
    ∃ T : ℝ, ∀ {P X q Ω γ M w d e}, Trial P X q H I Ω γ M w d e → d ≤ 1/8 →
      ∀ z : ℂ, |z.im| < w →
        (deriv X z).1 ≠ 0 ∧ ‖(deriv X z).1⁻¹‖ ≤ T ∧ ‖deriv X z‖ ≤ T := by
  have pn := (abs_nonneg _).trans (i 0)
  refine ⟨N+8,?_⟩
  intro P X q Ω γ M w d e x sm z hz
  have close := (x.slope z hz).trans sm
  have lo := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans close)
  simp only [Prod.fst_sub,embedPoint,Complex.sub_re,Complex.ofReal_re] at lo
  obtain ⟨l,u⟩ := h z.re
  have b : 1/8 ≤ ‖(deriv X z).1‖ := by
    linarith [(abs_le.mp lo).1,Complex.re_le_norm (deriv X z).1]
  refine ⟨norm_pos_iff.mp (by linarith),?_,?_⟩
  · rw [norm_inv]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/8) b
    rw [one_div] at inv
    linarith
  · apply (norm_le_norm_sub_add (deriv X z) (embedPoint (deriv H z.re,deriv I z.re))).trans
    refine (add_le_add close (le_refl _)).trans ?_
    simp only [embedPoint,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ deriv H z.re by linarith),add_comm,← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [i z.re])

end PlasmaLean.Circular.Construction.Flow.Persist
