/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedDrift

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

variable {ε C r : ℝ} {H : ℝ → ℝ}
theorem wp (ε r : ℝ) : 0 ≤ w ε r := by unfold w; positivity

theorem wr (ε : ℝ) (p : 0 < r) : w ε r * r^2 ≤ 1 := by
  rw [w,inv_mul_le_iff₀ (by positivity),mul_one]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem slopes (p : 0 < r) (c : 0 ≤ C) (dh : DifferentiableAt ℝ H r)
    (a : |H r| ≤ C*r^3) (b : |deriv H r| ≤ C*r^2) (ε : ℝ) :
    DifferentiableAt ℝ (k ε H) r ∧ |k ε H r| ≤ C*r ∧ |deriv (k ε H) r| ≤ 3*C := by
  have d : HasDerivAt (w ε) (-2*r*(w ε r)^2) r := by
    have h := (((hasDerivAt_id' r).pow 2).const_add (ε^2)).inv (by simp; positivity)
    convert h using 1
    · rfl
    unfold w
    simp only [Pi.pow_apply,div_eq_mul_inv,← inv_pow]
    push_cast
    ring
  have j : HasDerivAt (k ε H) _ r := dh.hasDerivAt.mul d
  have m := wp ε r
  have l := wr ε p
  have t : |H r| *w ε r ≤ C*r :=
    (mul_le_mul_of_nonneg_right a m).trans (by
      convert mul_le_mul_of_nonneg_left l (show 0 ≤ C*r by positivity) using 1 <;> ring)
  refine ⟨j.differentiableAt,by rwa [k,abs_mul,abs_of_nonneg m],?_⟩
  rw [j.deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg m,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos p,
    abs_of_nonneg (sq_nonneg (w ε r)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have x := mul_le_mul_of_nonneg_right t (show 0 ≤ 2*r*w ε r by positivity)
  have y := mul_le_mul_of_nonneg_left l c
  nlinarith only [x,y,mul_le_mul_of_nonneg_right b m]

/-- On a bounded momentum ball the inverse-cube law ν = κ/r³ gives
the required radial vanishing even after a smooth cutoff. -/
theorem cube {χ : ℝ → ℝ} {P B : ℝ} (p : 0 < r) (u : r ≤ P)
    (d : DifferentiableAt ℝ χ r) (a : |χ r| ≤ 1) (b : |deriv χ r| ≤ B)
    (q : ℝ) :
    let H := fun s => q*χ s*s^3
    DifferentiableAt ℝ H r ∧ |H r| ≤ |q| *r^3 ∧
    |deriv H r| ≤ |q| *(B*P+3)*r^2 := by
  have h := (d.hasDerivAt.const_mul q).mul ((hasDerivAt_id' r).pow 3)
  refine ⟨h.differentiableAt,?_,?_⟩
  · dsimp
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < r^3)]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) a
  rw [show deriv (fun s => q*χ s*s^3) r = _ from h.deriv]
  refine (abs_add_le _ _).trans ?_
  simp only [Pi.pow_apply,Nat.cast_ofNat,mul_one,abs_mul,abs_pow,abs_of_pos p,
    abs_of_pos (by norm_num : (0:ℝ)<3)]
  have y := mul_le_mul b u p.le ((abs_nonneg _).trans b)
  have l := mul_le_mul_of_nonneg_left y (show 0 ≤ |q| *r^2 by positivity)
  have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 3*|q| *r^2 by positivity)
  norm_num
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
