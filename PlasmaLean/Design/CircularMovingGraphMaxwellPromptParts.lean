/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineMagnetic
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDuhamel

/-! # The two parts of the prompt Maxwell disturbance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

/-- Electric field, embedded in the six-component state. -/
def electric (U : State) : State := (1/2 : ℝ) • (U + reverse U)

/-- Magnetic field, embedded in the six-component state. -/
def induction (U : State) : State := (1/2 : ℝ) • (U - reverse U)

theorem reverse_reverse (U : State) : reverse (reverse U) = U := by
  apply Lp.ext
  filter_upwards [reverse_ae (reverse U),reverse_ae U] with x p q
  rw [p,q]
  ext i
  fin_cases i <;> simp [parity]

theorem reverse_norm (U : State) : ‖reverse U‖ = ‖U‖ := by
  have e := reverse_pair U (reverse U)
  rw [reverse_reverse,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  have h : ‖reverse U‖ ^ 2 = ‖U‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem partition (U : State) : ‖electric U‖ ^ 2 + ‖induction U‖ ^ 2 = ‖U‖ ^ 2 := by
  rw [electric,induction,norm_smul,norm_smul,mul_pow,mul_pow,norm_add_sq (𝕜:=ℂ),
    norm_sub_sq (𝕜:=ℂ),reverse_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem electric_diff (U V : State) : electric (U - V) = electric U - electric V := by
  simp only [electric,map_sub,smul_add,smul_sub]
  abel

theorem induction_diff (U V : State) : induction (U - V) = induction U - induction V := by
  simp only [induction,map_sub,smul_sub]
  abel

theorem electric_zero {U : State} (h : reverse U = -U) : electric U = 0 := by
  simp [electric,h]

theorem magnetic_parity {U : State} {B : Space → Space}
    (u : ∀ᵐ x, U x = magnetic (B x)) : reverse U = -U := by
  apply Lp.ext
  filter_upwards [reverse_ae U,Lp.coeFn_neg U,u] with x r i j
  rw [r,i,Pi.neg_apply,j]
  ext l
  fin_cases l <;> simp [parity,magnetic]

/-- Autocorrelation deficit of the launch state at time `t`. -/
def deficit (U : State) (t : ℝ) : ℝ := (inner ℂ (U - free t U) U).re

theorem increment (U : State) (t : ℝ) :
    ‖free t U - U‖ ^ 2 = 2 * deficit U t := by
  rw [deficit,norm_sub_sq (𝕜:=ℂ),(free t).norm_map,inner_sub_left,
    inner_self_eq_norm_sq_to_K]
  change ‖U‖ ^ 2 - 2 * (inner ℂ (free t U) U).re + ‖U‖ ^ 2 =
    2 * (((‖U‖ : ℂ) ^ 2 - inner ℂ (free t U) U).re)
  rw [Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem double_time {U : State} (h : reverse U = -U) (t : ℝ) :
    ‖electric (free t U)‖ ^ 2 = deficit U (2*t) / 2 := by
  rw [electric,reverse_free,h,map_neg,← sub_eq_add_neg,norm_smul,
    ← (free t).norm_map (free t U - free (-t) U),map_sub,← group,← group,
    add_neg_cancel,free_zero,← two_mul,mul_pow,increment,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
