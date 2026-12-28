/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxExpanding

/-! # The Gaussian and its spatial derivatives through order four -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


/-- The common factor 1 / √(4π) is omitted. The variable u is the
diffusion time, equal to half the variance. -/
def bell (u x : ℝ) := exp (-(x^2)/(4*u)) / √u
def first (u x : ℝ) := (-x/(2*u)) * bell u x
def second (u x : ℝ) := ((x^2-2*u)/(4*u^2)) * bell u x
def third (u x : ℝ) := ((-x^3+6*x*u)/(8*u^3)) * bell u x
def fourth (u x : ℝ) := ((x^4-12*x^2*u+12*u^2)/(16*u^4)) * bell u x

theorem bell_pos (p : 0 < u) (x : ℝ) : 0 < bell u x :=
  div_pos (exp_pos _) (sqrt_pos_of_pos p)

theorem bell_le (p : 0 < u) (x : ℝ) : bell u x ≤ (√u)⁻¹ := by
  rw [bell,← one_div]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)

variable {U X : ℝ → ℝ} {d e : ℝ}

theorem bell_deriv (f : HasDerivAt U d t) (g : HasDerivAt X e t) (p : 0 < U t) :
    HasDerivAt (fun y => bell (U y) (X y))
      (e * first (U t) (X t) + d * second (U t) (X t)) t := by
  have a := (((g.pow 2).neg.div (f.const_mul 4) (by simpa using (by positivity : 4 * U t ≠ 0))).exp).div
    (f.sqrt p.ne') (sqrt_pos_of_pos p).ne'
  convert a using 1
  · rfl
  simp only [first,second,bell,Pi.pow_apply,Pi.neg_apply,Pi.div_apply]
  have v := sqrt_pos_of_pos p
  field_simp
  rw [sq_sqrt p.le]
  ring

theorem first_deriv (f : HasDerivAt U d t) (g : HasDerivAt X e t) (p : 0 < U t) :
    HasDerivAt (fun y => first (U y) (X y))
      (e * second (U t) (X t) + d * third (U t) (X t)) t := by
  have a := (g.neg.div (f.const_mul 2)
    (by simpa using (by positivity : 2 * U t ≠ 0))).mul (bell_deriv f g p)
  convert a using 1
  · rfl
  simp only [first,second,third,Pi.neg_apply,Pi.div_apply]
  field_simp
  ring

theorem second_deriv (f : HasDerivAt U d t) (g : HasDerivAt X e t) (p : 0 < U t) :
    HasDerivAt (fun y => second (U y) (X y))
      (e * third (U t) (X t) + d * fourth (U t) (X t)) t := by
  have a := (((g.pow 2).sub (f.const_mul 2)).div ((f.pow 2).const_mul 4)
    (by simpa using (by positivity : 4 * U t ^ 2 ≠ 0))).mul (bell_deriv f g p)
  convert a using 1
  · rfl
  simp only [first,second,third,fourth,Pi.pow_apply,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
