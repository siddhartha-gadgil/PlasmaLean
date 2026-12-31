/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Phase
public import PlasmaLean.Design.CircularGermFrequency

/-! # Rotation estimates in the scale of the unit minor axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {τ B s r : ℝ}

/-- The old normalization sets the product of the semiaxes equal to two.
At scale s in the unit-minor-axis convention its corresponding scale is
s/B. This changes the coefficient but leaves the actual angle unchanged. -/
theorem shift_scale (τ B s r : ℝ) :
    shift τ (s/B) r = shift (τ/B^2) s r := by
  unfold shift
  rw [div_pow]
  ring

theorem frequency_scale (a : GoodFrequency τ (s/B) r) :
    GoodFrequency (τ/B^2) s r := by
  refine ⟨a.1,?_⟩
  intro j hj
  have h := a.2 j hj
  rw [abs_div,abs_of_nonneg (sq_nonneg B)]
  change _ ≤ (j:ℝ) * ‖Complex.exp ((((j:ℝ)*shift (τ/B^2) s r) : ℝ) * Complex.I) - 1‖
  rw [← shift_scale,show s^2*(|τ|/B^2/(4*π)) = (s/B)^2*(|τ|/(4*π)) by rw [div_pow]; ring]
  exact h


private theorem chord_turn (x : ℝ) (k : ℤ) :
    ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ |x - k*(2*π)| := by
  have h := norm_exp_I_mul_ofReal_sub_one_le (x := x - k*(2*π))
  rw [mul_comm,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_mul,Complex.ofReal_ofNat,sub_mul,mul_assoc (k:ℂ),Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I,div_one,Real.norm_eq_abs] at h
  exact h

/-- A uniform lower bound for every integer translate, hence for distance
to the integers, with a constant independent of the scale s. -/
theorem frequency (h : GoodFrequency τ s r) :
    |shift τ s r - 2*π*omega| ≤ 4*|τ| *s^2 ∧
    ∀ j : ℕ, 0 < j → ∀ k : ℤ, |τ|/(8*π^2)*s^2/j ≤
      |(j:ℝ)*shift τ s r/(2*π)-k| := by
  constructor
  · rw [shift,show omega*(2*π)+s^2*(τ*r)-2*π*omega = r*τ*s^2 by ring,
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s),abs_of_nonneg (show 0 ≤ r by linarith [h.1.1])]
    gcongr
    exact h.1.2
  intro j hj k
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have up : s^2 * (|τ|/(4*π)) ≤ (j:ℝ)*|(j:ℝ)*shift τ s r - k*(2*π)| :=
    (h.2 j hj).trans (mul_le_mul_of_nonneg_left (chord_turn _ k) pj.le)
  rw [div_sub' two_pi_pos.ne',mul_comm (2*π) (k:ℝ),abs_div,abs_of_pos two_pi_pos,
    div_le_div_iff₀ pj two_pi_pos]
  rw [mul_comm _ (j:ℝ)]
  convert up using 1
  field_simp
  ring

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
