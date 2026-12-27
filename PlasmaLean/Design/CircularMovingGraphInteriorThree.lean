/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothStrip

/-! # Small real residuals on a fixed narrower complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Real PlasmaLean.Circular.CoilControl.Newton

/-- Rescale the argument so the interpolation parameter controls the
residual tolerance independently of the given strip width. -/
theorem strip_small {σ C ε : ℝ} (p : 0 < σ) (pc : 0 < C) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℂ → Angles,
      (∀ z : ℂ, |z.im| < 32*σ → DifferentiableAt ℂ f z) →
      (∀ z : ℂ, |z.im| < 32*σ → ‖f z‖ ≤ C) →
      (∀ t : ℝ, ‖f t‖ ≤ δ) → ∀ z : ℂ, |z.im| < 7*σ → ‖f z‖ ≤ ε := by
  let r := min 1 (ε / C)
  have pr : 0 < r := lt_min one_pos (div_pos pe pc)
  have small : C * r^9 ≤ ε := by
    have h : r^9 ≤ r := pow_le_of_le_one pr.le (min_le_left _ _) (by norm_num)
    rw [mul_comm]
    exact (le_div_iff₀ pc).mp (h.trans (min_le_right _ _))
  refine ⟨C*r^12,by positivity,?_⟩
  intro f hol bd real z hz
  let a := σ / r
  have pa : 0 < a := div_pos p pr
  have ar : a*r = σ := div_mul_cancel₀ σ pr.ne'
  let L := fun w : ℂ => (a : ℂ) * w
  have sub (w : ℂ) (hw : |w.im| < 32*r) : |(L w).im| < 32*σ := by
    simp only [L,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos pa]
    rw [← ar,mul_left_comm]
    exact mul_lt_mul_of_pos_left hw pa
  have narrower : |(z / (a : ℂ)).im| < 7*r := by
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos pa,div_lt_iff₀ pa,mul_assoc,mul_comm r,ar]
    exact hz
  have h := RotationSeries.strip_interpolate (f := f ∘ L) pr pc
    (fun w hw => (hol _ (sub w hw)).comp w (by unfold L; fun_prop))
    (fun w hw => bd _ (sub w hw))
    (fun t => by simpa only [Function.comp_apply,L,Complex.ofReal_mul] using real (a*t))
    _ narrower
  simpa only [Function.comp_apply,L,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr pa.ne')] using
    h.trans small

end PlasmaLean.Circular.Construction.Flow.Persist
