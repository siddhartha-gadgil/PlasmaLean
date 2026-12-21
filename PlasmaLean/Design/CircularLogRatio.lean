/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStageReduction
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A regular logarithmic factor for the normal multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set

def logRatio := dslope (fun x : ℝ => Real.log (1+x)) 0

theorem logRatio_zero : logRatio 0 = 1 := by
  rw [logRatio, dslope_same]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)).deriv

theorem log_eq_mul_logRatio (x : ℝ) : Real.log (1+x) = x * logRatio x := by
  simpa [logRatio] using (sub_smul_dslope (fun t : ℝ => Real.log (1+t)) 0 x).symm

theorem scaled_log_eq (s a : ℝ) (hs : s ≠ 0) :
    Real.log (1+s^2*a) / s^2 = a * logRatio (s^2*a) := by
  rw [log_eq_mul_logRatio]
  field_simp

theorem analyticAt_logRatio {x : ℝ} (hx : -1 < x) : AnalyticAt ℝ logRatio x := by
  exact (AnalyticAt.log (f := fun t : ℝ => 1+t) (by fun_prop) (by linarith)).dslope 0

theorem logRatio_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, j ≤ n → ∀ x : ℝ, |x| ≤ 1/2 →
      ‖iteratedDeriv j logRatio x‖ ≤ C := by
  let I := Icc (-(1/2):ℝ) (1/2)
  have h (j : Fin (n+1)) : ContinuousOn (iteratedFDeriv ℝ j.val logRatio) I := by
    intro x hx
    have ha : AnalyticAt ℝ logRatio x := analyticAt_logRatio (by linarith [hx.1])
    exact (ha.contDiffAt.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  choose B hb using fun j => isCompact_Icc.exists_bound_of_continuousOn (h j)
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j hj x hx
  let i : Fin (n+1) := ⟨j, by omega⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hb i x (abs_le.mp hx)).trans ((hC (mem_range_self i)).trans (le_max_right _ _))

end PlasmaLean.Circular.Construction.Flow.CircleEquation
