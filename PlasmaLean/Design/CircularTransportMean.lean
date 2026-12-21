/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCohomology

/-! # Centering the transport equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real

open MeasureTheory
open scoped ComplexConjugate

def mean (f : Angles → ℂ) := coeff2 f 0

theorem mean_bound {s A : ℝ} {f : Angles → ℂ} (hs : 0 < s) (h : StripFunction s A f) :
    ‖mean f‖ ≤ A := by
  simpa [mean, lengthK] using h.decay (half_pos hs) (half_lt_self hs) 0

private def avg (f : ℝ → ℂ) := (2*(π:ℂ))⁻¹ * ∫ t in (0:ℝ)..2*π, f t

private theorem mean_eq (f : Angles → ℂ) :
    mean f = avg (fun y => avg (fun x => f (x,y))) := by
  simp [mean, coeff2, row, coeff1, avg]

private theorem avg_const (c : ℂ) : avg (fun _ => c) = c := by
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [avg, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast
  field_simp

theorem mean_const (c : ℂ) : mean (fun _ => c) = c := by
  simp only [mean_eq, avg_const]

private theorem avg_mul (c : ℂ) (f : ℝ → ℂ) : avg (fun x => c*f x) = c * avg f := by
  rw [avg, intervalIntegral.integral_const_mul, avg]
  ring

theorem mean_mul (c : ℂ) (f : Angles → ℂ) : mean (fun p => c*f p) = c*mean f := by
  rw [mean_eq, mean_eq]
  simp only [avg_mul]

private theorem avg_real {f : ℝ → ℂ} (hf : ∀ x, (f x).im = 0) : (avg f).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h (x : ℝ) : conj (f x) = f x := Complex.conj_eq_iff_im.mpr (hf x)
  rw [avg, map_mul, intervalIntegral.integral_of_le (by positivity), ← integral_conj]
  simp [h, map_ofNat]

theorem mean_real {f : Angles → ℂ} (hf : ∀ x y : ℝ, (f (x,y)).im = 0) : (mean f).im = 0 := by
  rw [mean_eq]
  exact avg_real fun y => avg_real fun x => hf x y

private theorem avg_add {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _), mul_add]

private theorem avg_cont {f : Angles → ℂ} (cf : Continuous (fun p : ℝ × ℝ => f (p.1,p.2))) :
    Continuous (fun y : ℝ => avg (fun x => f (x,y))) := by
  unfold avg
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact cf.comp continuous_swap

theorem mean_add {f g : Angles → ℂ} (cf : Continuous (fun p : ℝ × ℝ => f (p.1,p.2)))
    (cg : Continuous (fun p : ℝ × ℝ => g (p.1,p.2))) :
    mean (fun p => f p + g p) = mean f + mean g := by
  rw [mean_eq, mean_eq, mean_eq, ← avg_add (avg_cont cf) (avg_cont cg)]
  congr 1
  funext y
  exact avg_add (cf.comp (continuous_id.prodMk continuous_const))
    (cg.comp (continuous_id.prodMk continuous_const))

end PlasmaLean.Circular.CoilControl.Newton
