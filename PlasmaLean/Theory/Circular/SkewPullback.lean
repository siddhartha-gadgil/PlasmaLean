/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Naturality of the antisymmetric derivative of a one-form -/

public section
namespace PlasmaLean.Circular
open Filter Topology

theorem skew_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : E → F} {L : F → F →L[ℝ] ℝ} {P : E → E →L[ℝ] ℝ} {x : E}
    (cx : ContDiffAt ℝ 2 X x) (dl : DifferentiableAt ℝ L (X x))
    (h : ∀ᶠ y in 𝓝 x, ∀ v, P y v = L (X y) (fderiv ℝ X y v)) (v w : E) :
    fderiv ℝ P x v w - fderiv ℝ P x w v =
      fderiv ℝ L (X x) (fderiv ℝ X x v) (fderiv ℝ X x w) -
      fderiv ℝ L (X x) (fderiv ℝ X x w) (fderiv ℝ X x v) := by
  have dx := cx.differentiableAt two_ne_zero
  have ddx : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (cx.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt one_ne_zero
  have eq : P =ᶠ[𝓝 x] (fun y => ((L ∘ X) y).comp (fderiv ℝ X y)) :=
    h.mono fun _ hy => ContinuousLinearMap.ext hy
  have atPair (a b : E) : fderiv ℝ P x a b =
      L (X x) (fderiv ℝ (fderiv ℝ X) x a b) +
      fderiv ℝ L (X x) (fderiv ℝ X x a) (fderiv ℝ X x b) := by
    rw [eq.fderiv_eq, fderiv_clm_comp (dl.comp x dx) ddx, fderiv_comp x dl dx]
    rfl
  rw [atPair,atPair,cx.isSymmSndFDerivAt (by simp) v w,add_sub_add_left_eq_sub]

end PlasmaLean.Circular
