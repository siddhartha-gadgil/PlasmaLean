/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointLaw

/-! # Normal-line weight and Lorentz specialization of the corrected test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

namespace Corrector
variable {α B ε : ℝ} {p E V A : Space} (a : Corrector α B)

end Corrector

/-- An integrable normal weight with unit logarithmic slope. -/
def beta (z : ℝ) := exp (-√(1+z^2))

theorem beta_pos (z : ℝ) : 0 < beta z := exp_pos _

theorem beta_smooth : ContDiff ℝ ∞ beta := by
  have c : ContDiff ℝ ∞ (fun z : ℝ => 1+z^2) := by fun_prop
  exact (c.sqrt (fun z => by positivity)).neg.exp

theorem beta_slope (z : ℝ) : |deriv beta z| ≤ beta z := by
  have g := (((((hasDerivAt_id' z).pow 2).const_add 1).sqrt
    (show 1+z^2 ≠ 0 by positivity)).neg.exp)
  have t : |z| ≤ √(1+z^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  simp only [Pi.neg_apply,Pi.pow_apply] at g
  unfold beta
  rw [g.deriv]
  norm_num [abs_mul,abs_div,abs_neg,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
    linarith)

theorem beta_integrable : Integrable beta := by
  have i : Integrable (fun x : ℝ => exp (-‖x‖)) := by
    apply (integrable_fun_norm_addHaar volume (f := fun y => exp (-y))).mpr
    simpa [smul_eq_mul] using
      integrableOn_rpow_mul_exp_neg_rpow (s := 0) (p := 1) (by norm_num) (by norm_num)
  apply i.mono' beta_smooth.continuous.aestronglyMeasurable
  filter_upwards with x
  rw [beta,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,neg_le_neg_iff]
  exact le_sqrt_of_sq_le (by rw [Real.norm_eq_abs,sq_abs]; linarith)

theorem beta_move {T : ℝ} (x y : ℝ) (hy : |y| ≤ T) :
    beta x ≤ exp T * beta (x+y) := by
  rw [beta,beta,← exp_add,exp_le_exp]
  have q : |x| ≤ √(1+x^2) := le_sqrt_of_sq_le (by rw [sq_abs];linarith)
  have u : √(1+(x+y)^2) ≤ √(1+x^2)+|y| := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 2
    rw [sq_abs] at h
    nlinarith [sq_sqrt (show 0 ≤ 1+x^2 by positivity),sq_abs x,
      mul_le_mul_of_nonneg_right q (abs_nonneg y)]
  linarith

namespace Corrector
variable {α B ε : ℝ} {p E : Space} (a : Corrector α B)
    {F : ℝ × ℝ → Space} {x : ℝ × ℝ} {v η I : ℝ}

/-- Adjoint inequality (10) for radial particle speed times the momentum,
with charge already included in the fields. I can be any strip majorant. -/
theorem lorentz (f : ContDiff ℝ ∞ F) (hv : |v| ≤ 1)
    (e : ‖F x‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B)
    (pe : 0 < η) (h : η ≤ ε) (n : 0 ≤ I) (γ : ℝ) (M : Space)
    (j : ‖E + γ • cross p M‖ ≤ B)
    (d : ‖fderiv ℝ F x (1,v)‖ ≤ B * (1 + I/η))
    (err : ‖E-F x‖ ≤ B*I) :
    |fderiv ℝ (a.weighted ε beta F) (x,p) ((1,v),E + γ • cross p M) +
      α/‖p‖^3 * AngleTest.lap (fun q => a.weighted ε beta F (x,q)) p| ≤
      beta x.2 * w ε ‖p‖ * ((a.bound + 2) * (1 + I/η)) := by
  refine a.law beta_smooth f (beta_slope _) hv e l u pe h n j d ?_
  rw [inner_add_right,real_inner_smul_right,inner_cross_left_self,mul_zero,add_zero,
    ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left err l.le)

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
