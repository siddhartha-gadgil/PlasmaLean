/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearLocal


/-! # Uniform tangent bounds for trial curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

theorem Trial.tangent_bounds {τ s r : ℝ} {E : Plane → Plane}
    (g : InvariantGraph τ s r E) (input : CircleInput τ s r E) :
    ∃ B : ℝ, ∀ {P X q Ω γ M w d e},
      Trial P X q g.H (fun t => r+g.V t) Ω γ M w d e → d ≤ 1/4 →
      ∀ z : ℂ, |z.im| < w →
        (deriv X z).1 ≠ 0 ∧ ‖(deriv X z).1⁻¹‖ ≤ B ∧ ‖deriv X z‖ ≤ B := by
  obtain ⟨N,ref⟩ := reference_exists g input
  have a := ref (fun v => embedPoint (twistStep τ s E (v.1.re,v.2.re)))
    (fun x _ => by simp [embedPoint])
  refine ⟨N+4,?_⟩
  intro P X q Ω γ M w d e x sm z hz
  have close := (x.slope z hz).trans sm
  have lo := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans close)
  simp only [Prod.fst_sub,embedPoint,Complex.sub_re,Complex.ofReal_re] at lo
  have b : 1/4 ≤ ‖(deriv X z).1‖ := by
    linarith [(abs_le.mp lo).1,a.low z.re,Complex.re_le_norm (deriv X z).1]
  refine ⟨norm_pos_iff.mp (by linarith),?_,?_⟩
  · rw [norm_inv]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) b
    rw [one_div] at inv
    linarith [a.bounded]
  · have bound := norm_le_norm_sub_add (deriv X z)
      (embedPoint (deriv g.H z.re,deriv (fun t => r+g.V t) z.re))
    apply bound.trans
    refine (add_le_add close (le_refl _)).trans ?_
    simp only [embedPoint,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ deriv g.H z.re by linarith [a.low z.re])]
    rw [add_comm,← le_sub_iff_add_le]
    exact max_le (by linarith [(g.slope z.re).2,a.bounded]) (by linarith [a.high z.re])

end PlasmaLean.Circular.Construction.Flow.RotationSeries
