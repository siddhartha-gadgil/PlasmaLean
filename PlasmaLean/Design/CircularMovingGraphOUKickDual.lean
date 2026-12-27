/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphOUKickCurrent
public import PlasmaLean.Design.CircularMovingGraphBathOU
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A velocity-law estimate uniform in the time step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory Real
open scoped RealInnerProductSpace

variable {γ θ h n : ℝ}

theorem friction (pg : 0 < γ) (ph : 0 < h) :
    2*γ*h/(1 + 2*γ*h) ≤ 1 - Real.exp (-γ*h)^2 := by
  have e := Real.add_one_le_exp (2*γ*h)
  rw [sq,← Real.exp_add,show -γ*h + -γ*h = -(2*γ*h) by ring,Real.exp_neg]
  rw [div_le_iff₀ (by positivity)]
  have k : 1 + 2*γ*h ≤ Real.exp (2*γ*h) := by linarith only [e]
  have b := mul_le_mul_of_nonneg_left k (inv_pos.mpr (Real.exp_pos (2*γ*h))).le
  rw [inv_mul_cancel₀ (Real.exp_pos (2*γ*h)).ne'] at b
  linarith only [b]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The bound uses the incoming conditional law and remains meaningful
in a cell of zero density. The coefficient tends to θ/γ at small steps. -/
theorem ouKick_dual (pg : 0 < γ) (pt : 0 < θ) (ph : 0 < h) (pn : 0 ≤ n)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (fin : maxwellKL θ ν ≠ ⊤) (w : E) :
    h * (2 * ⟪w,n • (∫ y, y ∂ν)⟫ - n*‖w‖^2) ≤
      (θ/γ)*(1+2*γ*h) * kickDissipation θ (Real.exp (-γ*h)) n ν := by
  let m := ∫ y, y ∂ν
  have a := friction pg ph
  have r : Real.exp (-γ*h)^2 ≤ 1 :=
    sub_nonneg.mp (le_trans (by positivity) a)
  have b := (ouKick_drop_real pt r ν hν fin).2
  have l : 2 * ⟪w,m⟫ - ‖w‖^2 ≤ ‖m‖^2 := by
    have p := sq_nonneg ‖w-m‖
    rw [norm_sub_sq_real] at p
    linarith only [p]
  rw [real_inner_smul_right]
  unfold kickDissipation
  have c := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a
    (by positivity : 0 ≤ 2*θ)) (sq_nonneg ‖m‖)).trans b
  calc
    _ ≤ h*n*‖m‖^2 := by linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg ph.le pn)]
    _ = θ/γ*(1+2*γ*h)*(n*((2*γ*h/(1+2*γ*h))/(2*θ)*‖m‖^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c pn) (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
