/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTests

/-! # Finite Fourier mode control from an irrational winding and the mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem finite_modes {ω : ℝ} (irr : Irrational ω) (S : Finset (ℤ × ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ × ℤ → ℂ) (D : ℝ), 0 ≤ D → ‖f (0,0)‖^2 ≤ D →
      (∀ k ∈ S, ((k.1:ℝ)*ω+k.2)^2*‖f k‖^2 ≤ D) → ∑ k ∈ S, ‖f k‖^2 ≤ C*D := by
  let c := fun k : ℤ × ℤ => if k = (0,0) then (1:ℝ) else (((k.1:ℝ)*ω+k.2)^2)⁻¹
  have nn (k) : 0 ≤ c k := by unfold c; split <;> positivity
  refine ⟨(∑ k ∈ S, c k)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun k _ => nn k)) zero_lt_one,?_⟩
  intro f D pd mean bd
  rw [add_mul,one_mul,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (le_add_of_nonneg_right pd)
  intro k hk
  by_cases e : k = (0,0)
  · simpa [e,c] using mean
  have ne : (k.1:ℝ)*ω+k.2 ≠ 0 := by
    intro eq
    by_cases h : k.1 = 0
    · simp [h] at eq
      exact e (Prod.ext h eq)
    apply irr.ne_rat (-(k.2:ℚ) / k.1)
    push_cast
    rw [eq_div_iff (by exact_mod_cast h : (k.1:ℝ) ≠ 0)]
    linarith
  rw [show c k = (((k.1:ℝ)*ω+k.2)^2)⁻¹ from ite_eq_right e,le_inv_mul_iff₀ (sq_pos_of_ne_zero ne)]
  exact bd k hk

end PlasmaLean.Circular.Construction.Flow.Persist
