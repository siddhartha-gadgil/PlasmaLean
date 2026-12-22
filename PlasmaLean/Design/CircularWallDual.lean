/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTests

/-! # Weighted duality for finite Fourier tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

open scoped ComplexConjugate

theorem half_dual {ι : Type*} (S : Finset ι) (g : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (B : ℝ) (pos : 0 ≤ B)
    (test : ∀ a : ι → ℂ, ‖∑ i ∈ S, g i * a i‖^2 ≤ B * ∑ i ∈ S, w i * ‖a i‖^2) :
    ∑ i ∈ S, ‖g i‖^2 / w i ≤ B := by
  let a := fun i => conj (g i) / (w i : ℂ)
  have pair (i) : g i * a i = ((‖g i‖^2 / w i : ℝ) : ℂ) := by
    simp [a,← mul_div_assoc,Complex.mul_conj,Complex.sq_norm]
  have cost (i) : w i * ‖a i‖^2 = ‖g i‖^2 / w i := by
    simp only [a,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hw i)]
    have := hw i
    field_simp
  have bd := test a
  simp only [pair,cost,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at bd
  by_contra! e
  exact (not_lt_of_ge bd) (by rw [sq]; exact mul_lt_mul_of_pos_right e (pos.trans_lt e))

@[simp] theorem mode_cost (n : ℤ) (z : ℂ) : ‖(n:ℂ)*z‖^2 = (n:ℝ)^2*‖z‖^2 := by
  rw [norm_mul,mul_pow,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Persist

end PlasmaLean.Circular.Construction.Flow
