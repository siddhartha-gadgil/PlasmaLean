/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceLower

/-! # Smooth approximations to a crossing indicator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

/-- Smooth monotone transitions, with a uniform slope after rescaling. -/
theorem smooth_steps :
    ∃ D > (0:ℝ), ∀ κ > (0:ℝ), ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 ≤ deriv ψ t) ∧ (∀ t ≤ -κ, ψ t = 0) ∧
      (∀ t ≥ κ, ψ t = 1) ∧ (∀ t, ψ t ∈ Icc (0:ℝ) 1) ∧
      (∀ t, κ * deriv ψ t ≤ D) := by
  let f := Real.smoothTransition
  have s : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  have r (x) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  obtain ⟨C,bC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (s.continuous_deriv (by simp)).continuousOn
  let D := max C 1
  have d : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h (x : ℝ) : deriv f x ≤ D := by
    rcases lt_or_ge x 0 with i|i
    · have m : IsLocalMin f x := by
        filter_upwards with y
        rw [show f x = 0 from Real.smoothTransition.zero_of_nonpos i.le]
        exact (r y).1
      rw [m.deriv_eq_zero]
      exact d.le
    rcases le_or_gt x 1 with j|j
    · exact (le_abs_self _).trans ((bC _ ⟨i,j⟩).trans (le_max_left _ _))
    have m : IsLocalMax f x := by
      filter_upwards with y
      rw [show f x = 1 from Real.smoothTransition.one_of_one_le j.le]
      exact (r y).2
    rw [m.deriv_eq_zero]
    exact d.le
  refine ⟨D,d,?_⟩
  intro κ p
  let P := fun t : ℝ => (t+κ)/(2*κ)
  have c : ContDiff ℝ ∞ P := by unfold P; fun_prop
  have q : 0 < 2*κ := by positivity
  have m : Monotone (f ∘ P) :=
    Real.smoothTransition.monotone.comp (fun _ _ h => div_le_div_of_nonneg_right
      (add_le_add_left h _) q.le)
  refine ⟨f ∘ P,s.comp c,fun _ => m.deriv_nonneg,?_,?_,fun _ => r _,?_⟩
  · exact fun t u => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) q.le)
  · exact fun t u => Real.smoothTransition.one_of_one_le ((le_div_iff₀ q).mpr (by linarith))
  · intro t
    have e : HasDerivAt P (1 / (2*κ)) t := ((hasDerivAt_id' t).add_const κ).div_const _
    rw [(((s.differentiable (by simp) _).hasDerivAt).comp t e).deriv]
    rw [show κ * (deriv f (P t) * (1 / (2*κ))) = deriv f (P t) / 2 by field_simp]
    linarith [h (P t)]

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
