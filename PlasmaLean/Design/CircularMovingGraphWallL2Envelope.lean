/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Residual

/-! # Sharp passage of the magnetic test allowance to the limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


private theorem linear_bound {x a T : ℝ} (p : 0 ≤ a) (h : x^2 ≤ a*T) :
    |x| ≤ √a * √T := by
  rw [← Real.sqrt_mul p,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private theorem square_bound {x a T : ℝ} (p : 0 ≤ T) (h : |x| ≤ a * √T) :
    x^2 ≤ 2*(a^2/2)*T := by
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt p] at e
  linarith only [e]

/-- Add the four errors before squaring. In particular the leading
coefficient of E stays exactly one. -/
def allowance (E a b c d : ℝ) := (√(2*E) + √a + √b + √c + √d)^2/2

variable {E a b c d T x y u v : ℝ}

theorem allowance_nonneg : 0 ≤ allowance E a b c d := by unfold allowance; positivity

theorem first_bound (e : 0 ≤ E) (p : 0 ≤ T) (pa : 0 ≤ a)
    (X : x^2 ≤ 2*E*T) (U : (u-x)^2 ≤ a*T) : u^2 ≤ 2*allowance E a b c d*T := by
  apply square_bound p
  have z := linear_bound (mul_nonneg (by norm_num) e) X
  have y := linear_bound pa U
  have t : |u| ≤ |x| + |u-x| := by simpa using abs_add_le x (u-x)
  linarith only [z,y,t,mul_nonneg (sqrt_nonneg b) (sqrt_nonneg T),
    mul_nonneg (sqrt_nonneg c) (sqrt_nonneg T),mul_nonneg (sqrt_nonneg d) (sqrt_nonneg T)]

theorem last_bound (e : 0 ≤ E) (p : 0 ≤ T) (pd : 0 ≤ d)
    (X : x^2 ≤ 2*E*T) (U : (u-x)^2 ≤ d*T) : u^2 ≤ 2*allowance E a b c d*T := by
  rw [show allowance E a b c d = allowance E d a b c by unfold allowance; ring]
  exact first_bound e p pd X U

theorem middle_bound (e : 0 ≤ E) (p : 0 ≤ T) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (X : (x-y)^2 ≤ 2*E*T) (U : (u-x)^2 ≤ b*T) (V : (v-y)^2 ≤ c*T) :
    (u-v)^2 ≤ 2*allowance E a b c d*T := by
  apply square_bound p
  have z := linear_bound (mul_nonneg (by norm_num) e) X
  have left := linear_bound pb U
  have right := linear_bound pc V
  have t : |u-v| ≤ |x-y| + |u-x| + |v-y| := by
    rw [show u-v = (x-y)+(u-x)-(v-y) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith only [z,left,right,t,mul_nonneg (sqrt_nonneg a) (sqrt_nonneg T),
    mul_nonneg (sqrt_nonneg d) (sqrt_nonneg T)]

theorem allowance_limit {i o : CurvedFace} {f g : Label} (e : 0 ≤ E)
    (h : Half i f) (k : Half o g) (a b c d : ℝ) :
    Tendsto (fun S => allowance E (a*remainder i f S) (b*remainder i f S)
      (c*remainder o g S) (d*remainder o g S)) atTop (𝓝 E) := by
  have first (z : ℝ) := ((remainder_lim h).const_mul z).sqrt
  have second (z : ℝ) := ((remainder_lim k).const_mul z).sqrt
  have l := ((((((first a).const_add (√(2*E))).add (first b)).add (second c)).add
    (second d)).pow 2).div_const 2
  simp only [mul_zero,sqrt_zero,add_zero,sq_sqrt (show 0 ≤ 2*E by positivity),
    mul_div_cancel_left₀ E (show (2:ℝ) ≠ 0 by norm_num)] at l
  exact l

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
