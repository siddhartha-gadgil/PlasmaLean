/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDefs
public import PlasmaLean.Design.CircularModeCoeff
public import PlasmaLean.Design.CircularModeRecover

/-! # Absolute Fourier reconstruction in two angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

def row (f : Angles → ℂ) (j : ℤ) (y : ℂ) := coeff1 (fun x => f (x,y)) j

def coeff2 (f : Angles → ℂ) (k : Mode) := coeff1 (fun y => row f k.1 y) k.2

private theorem char_norm (j : ℤ) (x : ℝ) : ‖Complex.exp (Complex.I * j * x)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem recover_two {f : Angles → ℂ} (x y : ℝ)
    (cx : Continuous (fun u : ℝ => f (u,y)))
    (px : Function.Periodic (fun u : ℝ => f (u,y)) (2*Real.pi))
    (cy : ∀ j, Continuous (fun u : ℝ => row f j u))
    (py : ∀ j, Function.Periodic (fun u : ℝ => row f j u) (2*Real.pi))
    (su : Summable (coeff2 f)) :
    HasSum (fun k => coeff2 f k * wave k (x,y)) (f (x,y)) := by
  let g (k : Mode) := coeff2 f k * Complex.exp (Complex.I * k.2 * y)
  have sg : Summable g := by
    apply Summable.of_norm_bounded su.norm
    intro k
    simp only [g, norm_mul, char_norm, mul_one, le_refl]
  have ry (j : ℤ) : ∑' l, g (j,l) = row f j y :=
    (recover_one (cy j) (py j) (su.prod_factor j) y).tsum_eq
  have sr : Summable (fun j => row f j y) := by
    simpa only [ry] using sg.prod
  have rx := recover_one cx px sr x
  have fac (k : Mode) : coeff2 f k * wave k (x,y) =
      g k * Complex.exp (Complex.I * k.1 * x) := by
    rw [wave, phaseK_apply, mul_add, Complex.exp_add]
    simp only [g, ← mul_assoc Complex.I]
    ring
  simp_rw [fac]
  have full : Summable (fun k : Mode => g k * Complex.exp (Complex.I * k.1 * x)) := by
    apply Summable.of_norm_bounded sg.norm
    intro k
    simp only [norm_mul, char_norm, mul_one, le_refl]
  rw [full.hasSum_iff, full.tsum_prod]
  simp only [tsum_mul_right, ry]
  exact rx.tsum_eq

end PlasmaLean.Circular.CoilControl.Newton
