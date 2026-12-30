/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTracking

/-! # An integral lower estimate along every regular chord -/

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

/-- Test the change in a monotone step along a unit-time segment. -/
theorem segment_lower {g : Space → ℝ} (m : ContDiff ℝ ∞ g) {ψ : ℝ → ℝ}
    (s : ContDiff ℝ ∞ ψ) (n : ∀ t, 0 ≤ deriv ψ t) {C : ℝ} (p : 0 < C)
    {y v : Space} (a : ψ (g y) = 0) (b : ψ (g (y+v)) = 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, fderiv ℝ g (y + t • v) v ≤ C) :
    ENNReal.ofReal (1/C) ≤ ∫⁻ t in Ioc (0:ℝ) 1,
      ENNReal.ofReal (deriv ψ (g (y + t • v))) := by
  let P : ℝ → Space := fun t => y + t • v
  let F : ℝ → ℝ := fun t => deriv ψ (g (P t))
  let D : ℝ → ℝ := fun t => fderiv ℝ g (P t) v
  have q : Continuous P := by unfold P; fun_prop
  have c : Continuous F := (s.continuous_deriv (by simp)).comp (m.continuous.comp q)
  have l : Continuous D := ((m.continuous_fderiv (by simp)).comp q).clm_apply continuous_const
  have d (t : ℝ) : HasDerivAt (fun t => ψ (g (P t))) (F t * D t) t := by
    have j : HasDerivAt P v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    exact ((s.differentiable (by simp) _).hasDerivAt).comp t
      (((m.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t j)
  have hI : (∫ t in (0:ℝ)..1, F t * D t) = 1 := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((c.mul l).intervalIntegrable (μ:=volume) 0 1)
    simpa only [P,zero_smul,one_smul,add_zero,a,b,sub_zero] using e
  have qI : 1 ≤ (∫ t in (0:ℝ)..1, F t) * C := by
    rw [← intervalIntegral.integral_mul_const]
    apply le_trans hI.ge
    exact intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((c.mul l).intervalIntegrable 0 1)
      ((c.mul continuous_const).intervalIntegrable 0 1)
      (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (n _))
  have u := ENNReal.ofReal_le_ofReal ((div_le_iff₀ p).mpr qI)
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
    ((c.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun _ => n _)] at u
  exact u

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
