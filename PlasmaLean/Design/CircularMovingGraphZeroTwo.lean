/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphZeroExtend

/-! # Extending a scalar field with vanishing second jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
variable {U : Set Space} {b : Space → ℝ} {i o : CurvedFace}

theorem indicator_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Space → E} (c : ContDiff ℝ 1 b)
    (z : ∀ x ∈ frontier U, b x = 0 ∧ fderiv ℝ b x = 0) :
    Differentiable ℝ (U.indicator b) ∧ fderiv ℝ (U.indicator b) = U.indicator (fderiv ℝ b) := by
  obtain ⟨d,_⟩ := contDiff_one_iff_fderiv.mp c
  have a (x : Space) : HasFDerivAt (U.indicator b) (U.indicator (fderiv ℝ b) x) x := by
    by_cases h : x ∈ interior U
    · rw [indicator_of_mem (interior_subset h)]
      apply (d x).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy using indicator_of_mem hy _
    by_cases k : x ∈ closure U
    · obtain ⟨p,q⟩ := z x ⟨k,h⟩
      have r : U.indicator b x = 0 := by simp [indicator,p]
      have s : U.indicator (fderiv ℝ b) x = 0 := by simp [indicator,q]
      have t := hasFDerivAt_iff_isLittleO.mp (d x).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO]
      simp only [p,q,r,s,zero_apply,sub_zero] at t ⊢
      apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      filter_upwards [t.bound hε] with y hy
      exact le_trans (norm_indicator_le_norm_self _ _) hy
    · rw [indicator_of_notMem (mt (fun h => subset_closure h) k)]
      apply (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds k] with y hy
      exact indicator_of_notMem (mt (fun h => subset_closure h) hy) _
  exact ⟨fun x => (a x).differentiableAt,funext fun x => (a x).fderiv⟩

theorem indicator_two (c : ContDiff ℝ 2 b)
    (z : ∀ x ∈ frontier U, b x = 0 ∧ fderiv ℝ b x = 0 ∧ fderiv ℝ (fderiv ℝ b) x = 0) :
    ContDiff ℝ 2 (U.indicator b) := by
  obtain ⟨d,e⟩ := indicator_derivative (U := U) (c.of_le (by norm_num))
    (fun x hx => ⟨(z x hx).1,(z x hx).2.1⟩)
  have cg : ContDiff ℝ 1 (fderiv ℝ b) := c.fderiv_right (by norm_num)
  obtain ⟨p,q⟩ := indicator_derivative cg (U := U) (fun x hx => (z x hx).2)
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨d, by simp, ?_⟩
  rw [e,contDiff_one_iff_fderiv,q]
  exact ⟨p,(contDiff_one_iff_fderiv.mp cg).2.indicator (fun x hx => (z x hx).2.2)⟩

theorem zero_extend_two (c : ContDiff ℝ 4 b) (k : HasCompactSupport b)
    (z : ∀ x ∈ frontier U, fieldDiv (gradient b) x = 0 ∧
      fderiv ℝ (fieldDiv (gradient b)) x = 0 ∧
      fderiv ℝ (fderiv ℝ (fieldDiv (gradient b))) x = 0) :
    ContDiff ℝ 2 (U.indicator (fieldDiv (gradient b))) ∧
      HasCompactSupport (U.indicator (fieldDiv (gradient b))) := by
  have cg : ContDiff ℝ 3 (gradient b) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  have cd : ContDiff ℝ 2 (fderiv ℝ (gradient b)) := cg.fderiv_right (by norm_num)
  refine ⟨indicator_two ?_ z, ?_⟩
  · unfold fieldDiv divOp
    fun_prop
  · have kg : HasCompactSupport (gradient b) := by
      refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
      intro x hx he
      exact hx (by simp [_root_.gradient, he])
    refine (kg.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx he
    exact hx (by simp [indicator,fieldDiv,divOp,he])

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
