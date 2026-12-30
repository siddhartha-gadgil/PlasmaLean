/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodL1

/-! # Uniform smoothing of weak gradients on interior compacta -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit

variable {U : Set Space} [IsFiniteMeasure (volume.restrict U)]

theorem average_error (u : gradientSpace U)
    (g : potentials) (b : ContDiffBump (0 : Space)) (x w : Space)
    {C ε : ℝ} (cp : 0 < C)
    (bound : ∀ t, ‖b.normed volume t‖ ≤ C)
    (near : ball x b.rOut ⊆ U)
    (close : ∀ᵐ y ∂volume.restrict U, y ∈ ball x b.rOut → ‖u.val y-w‖ ≤ ε) :
    let v := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g.val
    ‖_root_.gradient v x - w‖ ≤ C * (∫ y in U, ‖_root_.gradient g.val y-u.val y‖) + ε := by
  intro v
  let H := fun y => b.normed volume (x-y)
  let f := _root_.gradient g.val
  let Y : Space → Space →L[ℝ] ℝ := innerSL ℝ
  have eh (y) (m : H y ≠ 0) : y ∈ ball x b.rOut := by
    have e : x-y ∈ Function.support (b.normed volume) := m
    rwa [b.support_normed_eq,mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at e
  have off (y) (m : y ∉ U) : H y = 0 := by
    by_contra h
    exact m (near (eh y h))
  have ih : Integrable H (volume.restrict U) :=
    (integrable_const C).mono' (b.continuous_normed.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun _ => bound _)
  have mh : (∫ y in U, H y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero off,integral_sub_left_eq_self,b.integral_normed]
  obtain ⟨cg,kg⟩ := test_regularity g
  have cf := cg.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  have dv : fderiv ℝ v x = ∫ y in U, H y • fderiv ℝ g.val y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y h; rw [off y h,zero_smul])]
    rw [(kg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      b.continuous_normed.locallyIntegrable cf x).fderiv,convolution_eq_swap]
    rfl
  have eq : ‖_root_.gradient v x - w‖ =
      ‖∫ y in U, H y • (Y (f y-w))‖ := by
    rw [← (toDual ℝ Space).norm_map, map_sub]
    unfold _root_.gradient
    rw [LinearIsometryEquiv.apply_symm_apply,dv]
    have e (y) : Y (f y - w) = fderiv ℝ g.val y - toDual ℝ Space w := by
      change toDual ℝ Space (_root_.gradient g.val y - w) = _
      rw [map_sub,_root_.gradient,LinearIsometryEquiv.apply_symm_apply]
    have j : Integrable (fun y => H y • fderiv ℝ g.val y) (volume.restrict U) := by
      apply Integrable.restrict
      exact ((b.continuous_normed.comp (continuous_const.sub continuous_id)).smul
        (cf.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport (kg.fderiv ℝ).smul_left
    simp_rw [e,smul_sub]
    rw [integral_sub j (ih.smul_const _),integral_smul_const,mh,one_smul]
  have m := ((test_gradient_mem U cg kg).sub (Lp.memLp u.val)).integrable (by norm_num)
  rw [eq]
  have z := (m.norm.const_mul C).add (ih.mul_const ε)
  refine (norm_integral_le_of_norm_le z ?_).trans ?_
  · filter_upwards [close] with y hy
    have p := b.nonneg_normed (μ := volume) (x-y)
    change 0 ≤ H y at p
    change ‖H y • toDual ℝ Space (f y-w)‖ ≤ C * ‖f y-u.val y‖ + H y * ε
    by_cases a : H y = 0
    · rw [a,zero_smul,norm_zero,zero_mul,add_zero]
      positivity
    rw [norm_smul,LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (u.val y) _).trans
      (add_le_add le_rfl (hy (eh y a)))) (norm_nonneg (H y))).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _))
      (by rw [Real.norm_eq_abs,abs_of_nonneg p])
  · simp only [Pi.add_apply]
    rw [integral_add (m.norm.const_mul C) (ih.mul_const ε),integral_const_mul,
      integral_mul_const,mh,one_mul]
    exact le_rfl

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
