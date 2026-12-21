/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationInverse


/-! # The zeroth Fourier coefficient on a rotation band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

def avg (f : ℂ → ℂ) := coefficients f 0

theorem Band.avg_bound {b A : ℝ} {f : ℂ → ℂ} (h : Band b A f) (p : 0 < b) :
    ‖avg f‖ ≤ A := by
  simpa [avg] using h.envelope (half_pos p) (half_lt_self p) 0

theorem avg_real {f : ℂ → ℂ} (re : ∀ x : ℝ, (f x).im = 0) : (avg f).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simpa only [avg,coefficients,neg_zero] using coeff_conj
    (f := fun x : ℝ => f x) (g := fun x : ℝ => f x)
    (fun x => Complex.conj_eq_iff_im.mpr (re x)) 0

theorem avg_eq (f : ℂ → ℂ) :
    avg f = (2*(π:ℂ))⁻¹ * ∫ x : ℝ in 0..2*π, f x := by
  simp [avg,coefficients,coeff1]

theorem Band.avg_affine {b A B : ℝ} {f g : ℂ → ℂ}
    (h : Band b A f) (j : Band b B g) (p : 0 < b) (c : ℂ) :
    avg (fun z => f z + c * g z) = avg f + c * avg g := by
  have cf : Continuous (fun x : ℝ => f x) := continuous_iff_continuousAt.mpr
    fun x => (h.hol x (by simp [p])).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have cg : Continuous (fun x : ℝ => c * g x) := continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x =>
      (j.hol x (by simp [p])).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  rw [avg_eq,avg_eq,avg_eq,intervalIntegral.integral_add
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

theorem avg_one : avg (fun _ => 1) = 1 := by
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [avg_eq,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  push_cast
  field_simp

end PlasmaLean.Circular.Construction.Flow.RotationSeries
