/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Piola

/-! # Closed probes and volume bounds under twice differentiable moves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {X Y Z : Space → Space}
    {K U V D W : Set Space} {l μ p q δ H : ℝ} {f g : Label} {E : ℝ}
variable {A : Space → Space}

theorem backward (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    ContDiff ℝ 2 Ψ.symm := by
  choose L hl using iv
  apply Ψ.contDiff_symm (f₀' := L) _ c
  intro x
  rw [hl x]
  exact (c.differentiable (by norm_num) x).hasFDerivAt

theorem deriv_symm (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (y : Space) :
    fderiv ℝ Ψ.symm y = (fderiv ℝ Ψ (Ψ.symm y)).inverse := by
  have a := (c.differentiable (by norm_num) (Ψ.symm y)).hasFDerivAt.comp y
    ((backward c iv).differentiable (by norm_num) y).hasFDerivAt
  have eq := a.unique (show HasFDerivAt (Ψ ∘ Ψ.symm) (ContinuousLinearMap.id ℝ Space) y by
    simpa only [Homeomorph.self_comp_symm] using hasFDerivAt_id (𝕜 := ℝ) y)
  ext v : 1
  rw [← (iv (Ψ.symm y)).inverse_apply_self (fderiv ℝ Ψ.symm y v),
    show fderiv ℝ Ψ (Ψ.symm y) (fderiv ℝ Ψ.symm y v) = v from DFunLike.congr_fun eq v]

theorem closed_transport (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (test : ClosedTest (closure D) A) :
    ClosedTest (closure (Ψ '' D)) (transported Ψ A) := by
  have t : ClosedTest (Ψ.symm '' closure (Ψ '' D)) A := by
    erw [← Ψ.image_closure,Ψ.symm_image_image]
    exact test
  have u := t.pull (backward c iv)
  have e : transported Ψ A =
      fun y => (fderiv ℝ Ψ.symm y).adjoint (A (Ψ.symm y)) := by
    funext y
    rw [transported,deriv_symm c iv]
  rwa [e]

theorem closed_cost (c : ContDiff ℝ 2 Ψ)
    (md : MeasurableSet D) (cp : IsCompact (closure D)) (test : ClosedTest (closure D) A)
    {C : ℝ} (bound : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C) :
    (∫ y in Ψ '' D, ‖transported Ψ A y‖^2) ≤ C * ∫ x in D, ‖A x‖^2 := by
  have d (x) (_ : x ∈ D) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) D x :=
    (c.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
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

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
