/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedCostSmall
public import PlasmaLean.Design.CircularWallPullClosed

/-! # Moving closed wall probes with controlled cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Fields
open Filter Topology
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {D : Set Space} {A : Space → Space}

theorem transported_pair (Ψ : Space ≃ₜ Space) (A : Space → Space) (x a : Space) :
    ⟪a, transported Ψ A (Ψ x)⟫ = ⟪(fderiv ℝ Ψ x).inverse a, A x⟫ := by
  rw [transported,Ψ.symm_apply_apply,ContinuousLinearMap.adjoint_inner_right]

theorem RegularMove.closed_transport (h : RegularMove Ψ)
    (test : ClosedTest (closure D) A) :
    ClosedTest (closure (Ψ '' D)) (transported Ψ A) := by
  have t : ClosedTest (Ψ.symm '' closure (Ψ '' D)) A := by
    erw [← Ψ.image_closure,Ψ.symm_image_image]
    exact test
  have u := t.pull (h.backward.of_le (by norm_num))
  have e : transported Ψ A =
      fun y => (fderiv ℝ Ψ.symm y).adjoint (A (Ψ.symm y)) := by
    funext y
    obtain ⟨x,rfl⟩ := Ψ.surjective y
    rw [transported,Ψ.symm_apply_apply,h.deriv_symm,Ψ.symm_apply_apply]
  rwa [e]

theorem RegularMove.closed_cost (h : RegularMove Ψ)
    (md : MeasurableSet D) (cp : IsCompact (closure D)) (test : ClosedTest (closure D) A)
    {C : ℝ} (bound : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C) :
    (∫ y in Ψ '' D, ‖transported Ψ A y‖^2) ≤ C * ∫ x in D, ‖A x‖^2 := by
  have d (x) (_ : x ∈ D) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) D x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨U,_,sub,s,_⟩ := test
  have i : IntegrableOn (fun x => ‖A x‖^2) D :=
    (((s.continuousOn.mono sub).norm.pow 2).integrableOn_compact cp).mono_set subset_closure
  rw [← integral_const_mul,integral_image_eq_integral_abs_det_fderiv_smul volume md d
    Ψ.injective.injOn]
  refine integral_mono_of_nonneg ?_ (i.const_mul C) ?_
  · filter_upwards with x
    rw [Pi.zero_apply,smul_eq_mul]
    positivity
  filter_upwards with x
  rw [smul_eq_mul,transported,Ψ.symm_apply_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm _ _) 2) (abs_nonneg _)) ?_
  rw [mul_pow,← mul_assoc,ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (bound x) (sq_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
