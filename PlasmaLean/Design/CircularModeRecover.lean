/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCoeff
public import Mathlib.Analysis.Fourier.AddCircle


/-! # Fourier reconstruction for a full turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real


theorem mode_apply (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (x : AddCircle (2*π)) = Complex.exp (Complex.I*j*x) := by
  rw [AddCircle.fourier_coe_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  have hn : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

theorem recover_one {f : ℝ → ℂ} (cf : Continuous f) (per : Function.Periodic f (2*π))
    (su : Summable (coeff1 f)) (x : ℝ) :
    HasSum (fun j : ℤ => coeff1 f j * Complex.exp (Complex.I*j*x)) (f x) := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  let F : C(AddCircle (2*π),ℂ) := ⟨per.lift, by apply continuous_quot_lift; exact cf⟩
  have hf (t : ℝ) : F (t : AddCircle (2*π)) = f t := per.lift_coe t
  have eq : AddCircle.fourierCoeff F = coeff1 f := by
    funext j
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F j 0,zero_add,Complex.real_smul,coeff1]
    simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
      one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hf,mode_apply,smul_eq_mul,Int.cast_neg,mul_neg,neg_mul]
    exact mul_comm _ _
  rw [← eq] at su
  have sum := AddCircle.hasSum_fourier_series_apply_of_summable (f := F) su (x : AddCircle (2*π))
  simpa only [eq,hf,smul_eq_mul,mode_apply] using sum

end PlasmaLean.Circular.CoilControl.Newton
