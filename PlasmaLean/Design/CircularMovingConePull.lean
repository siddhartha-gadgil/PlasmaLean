/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeVector
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Almost everywhere pullback formula on completed gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.AmbientShift

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth




variable {U : Set Space} (P : AmbientShift) (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U)

include mu inv

theorem move_ae (t : ℝ) {p : Space → Prop} (h : ∀ᵐ x ∂volume.restrict U, p x) :
    ∀ᵐ x ∂volume.restrict U, p (P.move t x) := by
  apply (ae_restrict_iff' mu).mpr
  have a := (ae_restrict_iff' mu).mp h
  rw [ae_iff] at a ⊢
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((P.regular (-t)).differentiable (by simp)).differentiableOn a)
  intro x hx
  exact ⟨P.move t x,fun e => hx fun m => e (by rw [← inv t]; exact mem_image_of_mem _ m),
    P.inverse t x⟩

private theorem pull_test_ae (t : ℝ) (u : potentials) :
    ∀ᵐ x ∂volume.restrict U, (P.pullGradient U t (testMap U u)).val x =
      (P.jac t x).adjoint ((testMap U u).val (P.move t x)) := by
  rw [P.pullGradient_test mu inv]
  change ∀ᵐ x ∂volume.restrict U, (testVector U (P.pullTest t u)).val x =
    (P.jac t x).adjoint ((testVector U u).val (P.move t x))
  filter_upwards [testVector_ae U (P.pullTest t u), P.move_ae mu inv t (testVector_ae U u)]
    with x a b
  rw [a,b]
  change gradient (u.val ∘ P.move t) x = _
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp x ((test_regularity u).1.differentiable (by norm_num) _)
      ((P.regular t).differentiable (by simp) _)]
  rfl

/-- The pullback action on finite-energy gradients is given almost
everywhere by the adjoint Jacobian and composition with the shift. -/
theorem pull_ae (t : ℝ) (v : gradientSpace U) :
    ∀ᵐ x ∂volume.restrict U, (P.pullGradient U t v).val x =
      (P.jac t x).adjoint (v.val (P.move t x)) := by
  obtain ⟨z,hz,hv⟩ := mem_closure_iff_seq_limit.mp (testMap_dense U v)
  choose u hu using hz
  have a := (continuous_subtype_val.tendsto v).comp hv
  obtain ⟨m,hm,am⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  have b := (continuous_subtype_val.tendsto (P.pullGradient U t v)).comp
    (((P.pullGradient U t).continuous.tendsto v).comp (hv.comp hm.tendsto_atTop))
  obtain ⟨n,hn,bn⟩ := (tendstoInMeasure_of_tendsto_Lp b).exists_seq_tendsto_ae
  have e (j : ℕ) : ∀ᵐ x ∂volume.restrict U, (P.pullGradient U t (z j)).val x =
      (P.jac t x).adjoint ((z j).val (P.move t x)) := by
    rw [← hu j]
    exact P.pull_test_ae mu inv t _
  filter_upwards [P.move_ae mu inv t am,bn,ae_all_iff.mpr e] with x hx hy h
  refine tendsto_nhds_unique hy
    ((((P.jac t x).adjoint.continuous.tendsto _).comp (hx.comp hn.tendsto_atTop)).congr' ?_)
  exact Eventually.of_forall fun j => (h (m (n j))).symm


/-- A common essential supremum bound holds on a smaller collar. -/
theorem pull_sup {v : gradientSpace U} {S O : Set Space}
    (cs : IsCompact S) (op : IsOpen O) (inside : S ⊆ O)
    {C : ℝ} (bd : ∀ᵐ y ∂volume.restrict U, y ∈ O → ‖v.val y‖ ≤ C) :
    ∃ W : Set Space, IsOpen W ∧ S ⊆ W ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ᵐ y ∂volume.restrict U, y ∈ W → ‖(P.pullGradient U t v).val y‖ ≤ 2*C := by
  let D := Function.uncurry P.move ⁻¹' O ∩
    {p : ℝ × Space | ‖Function.uncurry P.jac p‖ < 2}
  have od : IsOpen D := (op.preimage P.smooth.continuous).inter
    (isOpen_lt P.jac_smooth.continuous.norm continuous_const)
  have sd : ({0} : Set ℝ) ×ˢ S ⊆ D := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = 0 at ht
    subst t
    exact ⟨by simpa [Function.uncurry,P.zero] using inside hy,
      by change ‖P.jac 0 y‖ < 2; norm_num [jac,show P.move 0 = id from funext P.zero]⟩
  obtain ⟨I,W,oi,ow,h,s,b⟩ := generalized_tube_lemma isCompact_singleton cs od sd
  refine ⟨W,ow,s,?_⟩
  filter_upwards [oi.mem_nhds (h (mem_singleton _))] with t ht
  filter_upwards [P.pull_ae mu inv t v,P.move_ae mu inv t bd] with y hy by' my
  obtain ⟨a,d⟩ := b (show (t,y) ∈ I ×ˢ W from ⟨ht,my⟩)
  rw [hy]
  apply ((P.jac t y).adjoint.le_opNorm _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (le_of_lt d) (by' a) (norm_nonneg _) (by norm_num)

end Persist.AmbientShift
end PlasmaLean.Circular.Construction.Flow
