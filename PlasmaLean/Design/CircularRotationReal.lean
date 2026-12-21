/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationDivisor
public import PlasmaLean.Design.CircularModeMean
public import PlasmaLean.Design.CircularModeReal

/-! # Reality and vanishing mean of the inverse rotation series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton
open scoped ComplexConjugate

theorem real_solution {f : ℝ → ℂ} (real : ∀ x, (f x).im = 0) (Ω x : ℝ) :
    (∑' k : ℤ, (coeff1 f k / divisor Ω k) * Complex.exp (Complex.I*k*x)).im = 0 := by
  have cf := coeff_conj (f := f) (g := f) (fun t => Complex.conj_eq_iff_im.mpr (real t))
  apply Complex.conj_eq_iff_im.mp
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k =>
    (coeff1 f k / divisor Ω k) * Complex.exp (Complex.I*k*x)))
  apply tsum_congr
  intro k
  rw [map_mul, map_div₀, cf, divisor_conj]
  simp [← Complex.exp_conj]

theorem mean_solution {f : ℝ → ℂ} {Ω : ℝ}
    (su : Summable (fun k => coeff1 f k / divisor Ω k)) :
    coeff1 (fun x : ℝ => ∑' k : ℤ, (coeff1 f k / divisor Ω k) *
      Complex.exp (Complex.I*k*x)) 0 = 0 := by
  refine (extract_one su 0).trans ?_
  simp [divisor]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
