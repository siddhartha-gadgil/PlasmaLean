/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Global Galerkin flow for a constant second-order operator -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Position and velocity evolve together by a bounded linear operator. -/
theorem bounded_wave_flow [CompleteSpace X] (A : X →L[ℝ] X) (u₀ v₀ : X) :
    ∃ u v : ℝ → X, u 0 = u₀ ∧ v 0 = v₀ ∧
      (∀ t, HasDerivAt u (v t) t) ∧ ∀ t, HasDerivAt v (A (u t)) t := by
  let P := ContinuousLinearMap.fst ℝ X X
  let Q := ContinuousLinearMap.snd ℝ X X
  let L : X × X →L[ℝ] X × X := Q.prod (A.comp P)
  let w (t : ℝ) := NormedSpace.exp (t • L) (u₀,v₀)
  have init : w 0 = (u₀,v₀) := by simp [w, NormedSpace.exp_zero]
  have dw (t : ℝ) : HasDerivAt w (L (w t)) t := by
    let ev := ContinuousLinearMap.apply ℝ (X × X) (u₀,v₀)
    exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
  exact ⟨P ∘ w, Q ∘ w, congrArg P init, congrArg Q init,
    fun t => P.hasFDerivAt.comp_hasDerivAt t (dw t),
    fun t => Q.hasFDerivAt.comp_hasDerivAt t (dw t)⟩

/-- Finite-dimensional Galerkin systems have global solutions for arbitrary
initial data even when their potential energy has negative directions. -/
theorem galerkin_flow [FiniteDimensional ℝ X] (A : X →L[ℝ] X) (u₀ v₀ : X) :
    ∃ u v : ℝ → X, u 0 = u₀ ∧ v 0 = v₀ ∧
      (∀ t, HasDerivAt u (v t) t) ∧ ∀ t, HasDerivAt v (A (u t)) t := by
  let _ := FiniteDimensional.completeSpace ℝ X
  exact bounded_wave_flow A u₀ v₀

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
