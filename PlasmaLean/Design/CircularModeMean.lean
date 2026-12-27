/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDouble
public import PlasmaLean.Design.CircularModeSeries

/-! # Extracting coefficients of absolutely convergent Fourier series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real

theorem extract_one {c : ℤ → ℂ} (sc : Summable c) (j : ℤ) :
    coeff1 (fun x => ∑' i, c i * Complex.exp (Complex.I * i * x)) j = c j := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  have h := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := 2*π) sc.norm) j
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ j 0, zero_add, Complex.real_smul] at h
  refine Eq.trans ?_ h
  simp only [coeff1, one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mode_apply, smul_eq_mul, Int.cast_neg, mul_neg, neg_mul]
  rw [mul_comm]
  congr 1
  exact tsum_congr (fun i => mul_comm _ _)

private theorem real_norm (j : ℤ) (x : ℝ) : ‖Complex.exp (Complex.I * j * x)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem series_row {a : Mode → ℂ} (su : Summable a) (j : ℤ) (y : ℝ) :
    row (series a) j y = ∑' l : ℤ, a (j,l) * Complex.exp (Complex.I * l * y) := by
  let g (k : Mode) := a k * Complex.exp (Complex.I * k.2 * y)
  have sg : Summable g := by
    apply Summable.of_norm_bounded su.norm
    intro k
    simp only [g, norm_mul, real_norm, mul_one, le_refl]
  refine Eq.trans ?_ (extract_one sg.prod j)
  unfold row
  congr 1
  funext x
  have fac (k : Mode) : a k * wave k (x,y) = g k * Complex.exp (Complex.I * k.1 * x) := by
    rw [wave, phaseK_apply, mul_add, Complex.exp_add]
    simp only [g, ← mul_assoc Complex.I]
    ring
  have full : Summable (fun k : Mode => g k * Complex.exp (Complex.I * k.1 * x)) := by
    apply Summable.of_norm_bounded sg.norm
    intro k
    simp only [norm_mul, real_norm, mul_one, le_refl]
  simp only [series, fac, full.tsum_prod, tsum_mul_right]

theorem series_coeff {a : Mode → ℂ} (su : Summable a) (k : Mode) :
    coeff2 (series a) k = a k := by
  unfold coeff2
  simp_rw [series_row su]
  exact extract_one (su.prod_factor k.1) k.2

theorem series_mean {a : Mode → ℂ} (su : Summable a) : coeff2 (series a) 0 = a 0 :=
  series_coeff su 0

end PlasmaLean.Circular.CoilControl.Newton
