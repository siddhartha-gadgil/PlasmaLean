/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidComparison

/-! # Uniqueness of positive polar angles modulo one full turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

open scoped Topology

variable {A B s x y I J : ℝ}

theorem polar_angle_eq (hA : 0 < A) (hB : 0 < B) (hs : s ≠ 0) (hi : 0 < I) (hj : 0 < J)
    (eq : s • polarPoint A B (x,I) = s • polarPoint A B (y,J)) :
    ∃ k : ℤ, x = y + k • (2*π) := by
  have h := smul_right_injective Plane hs eq
  have cx : √I * (A*cos x) = √J * (A*cos y) := congrArg Prod.fst h
  have sx : √I * (-B*sin x) = √J * (-B*sin y) := congrArg Prod.snd h
  rw [mul_left_comm, mul_left_comm (√J)] at cx sx
  have c := mul_left_cancel₀ hA.ne' cx
  have d := mul_left_cancel₀ (neg_ne_zero.mpr hB.ne') sx
  have radius : I = J := by
    calc
      I = (√I * sin x)^2 + (√I * cos x)^2 := by
        rw [mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one,sq_sqrt hi.le]
      _ = J := by rw [d,c,mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one,sq_sqrt hj.le]
  rw [radius] at c d
  have cc := mul_left_cancel₀ (sqrt_pos.mpr hj).ne' c
  have dd := mul_left_cancel₀ (sqrt_pos.mpr hj).ne' d
  have ht : cos (x-y) = 1 := by
    rw [cos_sub,cc,dd,← sq,← sq,add_comm,sin_sq_add_cos_sq]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp ht
  exact ⟨k,by rw [zsmul_eq_mul]; linarith⟩

theorem chart_angle_eq (hA : 0 < A) (hB : 0 < B) (hs : s ≠ 0) (hi : 0 < I) (hj : 0 < J)
    {e : OpenPartialHomeomorph Plane Plane}
    (hx : s • polarPoint A B (x,I) ∈ e.target) (hy : s • polarPoint A B (y,J) ∈ e.target)
    (eq : e.symm (s • polarPoint A B (x,I)) = e.symm (s • polarPoint A B (y,J))) :
    ∃ k : ℤ, x = y + k • (2*π) :=
  polar_angle_eq hA hB hs hi hj (e.symm.injOn hx hy eq)

end PlasmaLean.Circular.Construction.Flow
