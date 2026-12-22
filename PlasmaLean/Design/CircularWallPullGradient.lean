/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeCoercive

/-! # Bounding the physical gradient of a scalar extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem pull_gradient {P : BoxPoint → Space} {f : Space → ℝ} {p : BoxPoint} {C : ℝ}
    (dp : DifferentiableAt ℝ P p) (df : DifferentiableAt ℝ f (P p))
    (co : ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ P p v‖) :
    ‖_root_.gradient f (P p)‖ ≤ C * ‖fderiv ℝ (f ∘ P) p‖ := by
  let A := fderiv ℝ P p
  have inj : Function.Injective A.toLinearMap := by
    intro x y e
    have h := co (x-y)
    change A x = A y at e
    change ‖x-y‖ ≤ C * ‖A (x-y)‖ at h
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have sur : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  have pos : 0 ≤ C := by
    obtain ⟨x,hx⟩ := exists_ne (0:BoxPoint)
    exact (pos_of_mul_pos_left ((norm_pos_iff.mpr hx).trans_le (co x)) (norm_nonneg _)).le
  let g := _root_.gradient f (P p)
  by_cases hg : g = 0
  · change ‖g‖ ≤ _
    rw [hg,norm_zero]
    exact mul_nonneg pos (norm_nonneg _)
  obtain ⟨v,hv⟩ := sur g
  change fderiv ℝ P p v = g at hv
  have eq : fderiv ℝ (f ∘ P) p v = ‖g‖^2 := by
    rw [fderiv_comp p df dp,ContinuousLinearMap.comp_apply,hv,← inner_gradient_left]
    exact real_inner_self_eq_norm_sq g
  have bd := ((fderiv ℝ (f ∘ P) p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (co v) (norm_nonneg _))
  rw [eq,hv,Real.norm_of_nonneg (sq_nonneg _),sq,← mul_assoc,mul_comm _ C] at bd
  exact le_of_mul_le_mul_right bd (norm_pos_iff.mpr hg)

end Persist

end PlasmaLean.Circular.Construction.Flow
