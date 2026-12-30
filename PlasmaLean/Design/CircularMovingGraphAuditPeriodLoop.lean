/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodSmooth

/-! # Vanishing circulation for interior representatives of weak gradients -/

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

open scoped Interval

theorem loop_zero {U : Set Space} (u : gradientSpace U) [IsFiniteMeasure (volume.restrict U)]
    {V : Set Space} {W : Space → Space} (c : ContinuousOn W V)
    (a : ∀ᵐ x ∂volume.restrict U, x ∈ V → W x = u.val x)
    (o : IsOpen V) (v : V ⊆ U)
    {γ : ℝ → Space} (p : ContDiff ℝ 1 γ) {s t : ℝ} (cl : γ s = γ t)
    (i : MapsTo γ (uIcc s t) V) :
    ∫ y in s..t, ⟪W (γ y),deriv γ y⟫ = 0 := by
  have d := p.continuous_deriv le_rfl
  have k := (isCompact_uIcc (a:=s) (b:=t)).image p.continuous
  obtain ⟨M,m⟩ := isCompact_uIcc (a:=s) (b:=t) |>.exists_bound_of_continuousOn d.continuousOn
  let C := |M| + 1
  have pc : 0 < C := by unfold C; positivity
  suffices zz : ‖∫ y in s..t, ⟪W (γ y),deriv γ y⟫‖ ≤ 0 by exact norm_le_zero_iff.mp zz
  apply le_of_forall_pos_le_add
  intro ε h
  let δ := ε / (C * (|t-s| + 1))
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨f,cf,hf⟩ := uniform_approx u c a o v k i.image_subset pd
  have cg : Continuous (_root_.gradient f) :=
    (toDual ℝ Space).symm.continuous.comp (cf.continuous_fderiv one_ne_zero)
  have j := ((cg.comp p.continuous).inner (𝕜 := ℝ) d).intervalIntegrable s t (μ:=volume)
  have r := ((c.comp p.continuous.continuousOn i).inner (𝕜 := ℝ) d.continuousOn).intervalIntegrable
    (a:=s) (b:=t) (μ:=volume)
  simp only [Function.comp_apply] at j r
  have b : ∫ y in s..t, ⟪_root_.gradient f (γ y),deriv γ y⟫ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ γ) _ j]
    · simp only [Function.comp_apply,cl,sub_self]
    intro y _
    rw [inner_gradient_left]
    exact (cf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
      (p.differentiable one_ne_zero y).hasDerivAt
  rw [zero_add,← sub_zero (∫ y in s..t, ⟪W (γ y),deriv γ y⟫),← b,
    ← intervalIntegral.integral_sub r j]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=δ*C) ?_).trans ?_
  · intro y hy
    have z := uIoc_subset_uIcc hy
    simp only [← inner_sub_left,Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) pd.le)
    · rw [norm_sub_rev]
      exact hf _ (mem_image_of_mem γ z)
    exact (m y z).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) pc.le) pd.le).trans
      (div_mul_cancel₀ ε (show C * (|t-s|+1) ≠ 0 by positivity)).le

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
