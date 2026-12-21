/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # Stokes identity on the periodic rectangle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open MeasureTheory

theorem rectangle {a b : Plane → ℝ}
    (ca : ∀ q ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ 1 a q)
    (cb : ∀ q ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ 1 b q)
    (eq : ∀ q ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) 1, fderiv ℝ a q (0,1) = fderiv ℝ b q (1,0))
    (per : ∀ s ∈ Icc (0:ℝ) 1, b (2*π,s) = b (0,s)) :
    (∫ t in (0:ℝ)..2*π, a (t,1)) = ∫ t in (0:ℝ)..2*π, a (t,0) := by
  let D := fun t s : ℝ => fderiv ℝ a (t,s) (0,1)
  have cd : ContinuousOn (Function.uncurry D) (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) 1) :=
    fun q hq => ((ca q hq).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have ia (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun t => a (t,s)) volume 0 (2*π) := by
    apply ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le
    exact fun t ht => ((ca (t,s) ⟨ht,hs⟩).continuousAt.comp (f := fun t => (t,s))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have swap : (∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..1, D t s) =
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..2*π, D t s := by
    simp only [intervalIntegral.integral_of_le two_pi_pos.le,intervalIntegral.integral_of_le zero_le_one]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    exact (cd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (ia 1 (by simp)) (ia 0 (by simp))]
  trans ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..1, D t s
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le two_pi_pos.le]
    intro t ht
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => a (t,s))
    · rw [uIcc_of_le zero_le_one]
      intro s hs
      exact ((ca (t,s) ⟨ht,hs⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))
    · exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (cd.comp (f := fun s => (t,s)) (by fun_prop) (fun _ hs => ⟨ht,hs⟩))
  rw [swap]
  trans ∫ _s in (0:ℝ)..1, (0:ℝ)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    change (∫ t in (0:ℝ)..2*π, D t s) = 0
    refine Eq.trans ?_ (sub_eq_zero.mpr (per s hs))
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => b (t,s))
    · rw [uIcc_of_le two_pi_pos.le]
      intro t ht
      dsimp only [D]
      rw [eq _ ⟨ht,hs⟩]
      exact ((cb (t,s) ⟨ht,hs⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
    · exact ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le
        (cd.comp (f := fun t => (t,s)) (by fun_prop) (fun _ ht => ⟨ht,hs⟩))
  · simp

end PlasmaLean.Circular.Construction.Flow.Persist
