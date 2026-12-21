/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Control
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic

/-! # Exact fourth angular moment of a transported circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Real

/-- The complex transverse coordinate on the image of the unit circle. -/
def coord (a b : ℂ) (t : ℝ) := a * cos t + b * sin t

/-- Its velocity along the circle. -/
def vel (a b : ℂ) (t : ℝ) := b * cos t - a * sin t

/-- Periodic primitive of the oscillating part of the fourth moment. -/
def prim (a b : ℂ) (t : ℝ) :=
  -(coord a b t ^ 3 * vel a b t) / 4 -
    3/8 * (a^2+b^2) * (coord a b t * vel a b t)

/-- Differentiate before averaging so no Fourier convergence is needed. -/
theorem prim_deriv (a b : ℂ) (t : ℝ) :
    HasDerivAt (prim a b) (coord a b t ^ 4 - 3/8 * (a^2+b^2)^2) t := by
  have dc := (hasDerivAt_cos t).ofReal_comp
  have ds := (hasDerivAt_sin t).ofReal_comp
  have du : HasDerivAt (coord a b) (vel a b t) t := by
    convert (dc.const_mul a).add (ds.const_mul b) using 1
    · rfl
    unfold vel
    push_cast
    ring
  have dv : HasDerivAt (vel a b) (-coord a b t) t := by
    convert (dc.const_mul b).sub (ds.const_mul a) using 1
    · rfl
    unfold coord
    push_cast
    ring
  have E : coord a b t ^ 2 + vel a b t ^ 2 = a^2+b^2 := by
    have e : (sin t : ℂ)^2 + (cos t : ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq t
    unfold coord vel
    linear_combination (a^2+b^2)*e
  convert (((((du.mul du).mul du).mul dv).neg).div_const 4).sub
    ((du.mul dv).const_mul (3/8*(a^2+b^2))) using 1
  · funext x; simp [prim, pow_succ]
  rw [← E]
  simp only [Pi.mul_apply]
  ring

/-- Exact fourth moment for arbitrary complex columns of the ellipse. -/
theorem moment (a b : ℂ) :
    (∫ t in (0:ℝ)..2*π, coord a b t ^ 4) = (2*π) • ((3:ℂ)/8 * (a^2+b^2)^2) := by
  have hi : Continuous (fun t => coord a b t ^ 4) := by unfold coord; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _ => prim_deriv a b t) ((hi.sub continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero] at h
  have hp : prim a b (2*π) = prim a b 0 := by simp [prim, coord, vel]
  rw [hp, sub_self] at h
  exact sub_eq_zero.mp h

/-- Real frames produce the two components used in the quintic control. -/
theorem moment_frame (L : Frame) :
    (∫ t in (0:ℝ)..2*π, coord (L.a + L.c * Complex.I) (L.b + L.d * Complex.I) t ^ 4) =
      (2*π) • ((3:ℂ)/8 * (L.r + L.i * Complex.I)^2) := by
  rw [moment]
  have h : ((L.a : ℂ) + L.c * Complex.I)^2 + ((L.b : ℂ) + L.d * Complex.I)^2 =
      L.r + L.i * Complex.I := by
    apply Complex.ext <;> simp [Frame.r,Frame.i,pow_two] <;> ring
  rw [h]


/-- On the linear magnetic ellipse the slope has the computed value
when the two squared semiaxes differ by 4aI/w. -/
theorem magnetic_moment (A B a I w : ℝ) (h : A^2-B^2 = 4*a*I/w) :
    (∫ t in (0:ℝ)..2*π, coord A (B * Complex.I) t ^ 4) =
      ((magneticSlope a w * I^2 : ℝ) : ℂ) := by
  rw [moment, Complex.real_smul, mul_pow, Complex.I_sq, mul_neg_one, ← sub_eq_add_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, h]
  unfold magneticSlope
  push_cast
  ring

end PlasmaLean.Circular.Control
