/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationParts
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts for a bounded measurable physical drift -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

private theorem const_zero {f : Y → ℝ} (c : ContDiff ℝ 1 f) (s : HasCompactSupport f) (v : Y) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have j : Integrable (fderiv ℝ f) :=
    (c.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (s.fderiv ℝ)
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=v) (by simp)
    (by simpa using j.apply_continuousLinearMap v)
    (by simpa using c.continuous.integrable_of_hasCompactSupport s)
    (fun _ _ => differentiableAt_const _) (fun x _ => c.differentiable one_ne_zero x)
  simpa using l

variable (e : ℝ) {E B : ℝ → Space} (i : Fin 6) {A : ℝ}
    (m : Measurable E) (n : Measurable B) (a : ∀ z, ‖E z‖ ≤ A) (b : ∀ z, ‖B z‖ ≤ A)
include m n a b

theorem velocity_conservative : ZeroDiv (velocityField e E B i) := by
  intro f c s
  let g := fun u => f (-u)
  have cg : ContDiff ℝ 1 g := c.comp contDiff_id.neg
  have sg : HasCompactSupport g := s.comp_homeomorph (Homeomorph.neg Y)
  let V := velocityField e E B i
  obtain ⟨j,h⟩ := commutator_zero cg sg e i m n a b 0
  let D := fun u => fderiv ℝ g u (V 0 - V (0-u))
  have k : Integrable (fun u => fderiv ℝ g u (V 0)) :=
    direction_integrable cg sg continuous_const
  have eq (u : Y) : fderiv ℝ g u (V 0) - D u = - fderiv ℝ f (-u) (V (-u)) := by
    unfold D
    rw [map_sub,sub_sub_cancel,zero_sub]
    unfold g
    erw [((c.differentiable one_ne_zero (-u)).hasFDerivAt.comp u
      (hasFDerivAt_id (𝕜:=ℝ) u).neg).fderiv]
    simp
  have t : (∫ u, fderiv ℝ g u (V 0) - D u) = 0 := by
    rw [integral_sub k j,const_zero cg sg,h,sub_zero]
  rw [funext eq,integral_neg,integral_neg_eq_self (fun u => fderiv ℝ f u (V u)),
    neg_eq_zero] at t
  exact t

variable {f g : Y → ℝ}

theorem velocity_integrable (c : Continuous f) (d : ContDiff ℝ 1 g)
    (s : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => f x * fderiv ℝ g x (velocityField e E B i x)) := by
  let R := fun x => f x • fderiv ℝ g x
  have cr : Continuous R := c.smul (d.continuous_fderiv one_ne_zero)
  have sr : HasCompactSupport R := by
    rcases s with h|h
    · apply HasCompactSupport.of_support_subset_isCompact h.isCompact
      exact fun x hx => Classical.byContradiction fun o => hx (by simp [R,image_eq_zero_of_notMem_tsupport o])
    apply HasCompactSupport.of_support_subset_isCompact h.isCompact
    intro x hx
    by_contra o
    exact hx (by simp [R,fderiv_of_notMem_tsupport ℝ o])
  have j : Integrable R := cr.integrable_of_hasCompactSupport sr
  have t : Measurable (fun x => R x (velocityField e E B i x)) :=
    (show Continuous (fun y : (Y →L[ℝ] ℝ) × Y => y.1 y.2) by fun_prop).measurable.comp
      (cr.measurable.prodMk (velocity_meas e i m n))
  refine (j.norm.mul_const (max 1 (‖Flight.Species.charges e i‖ * (A+A)))).mono'
    t.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  exact ((R y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (velocity_bound e i a b y) (norm_nonneg _))

theorem velocity_parts (c : ContDiff ℝ 1 f) (d : ContDiff ℝ 1 g)
    (s : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => f x * fderiv ℝ g x (velocityField e E B i x)) ∧
    Integrable (fun x => g x * fderiv ℝ f x (velocityField e E B i x)) ∧
    (∫ x, f x * fderiv ℝ g x (velocityField e E B i x)) =
      -(∫ x, g x * fderiv ℝ f x (velocityField e E B i x)) := by
  have j := velocity_integrable e i m n a b c.continuous d s
  have k := velocity_integrable e i m n a b d.continuous c s.symm
  exact ⟨j,k,(velocity_conservative e i m n a b).parts c d s j k⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
