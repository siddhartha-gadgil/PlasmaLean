/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncident
public import PlasmaLean.Design.CircularWallShellDiv

/-! # Approximating ambient test gradients on a common compact set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit

open scoped Convolution ContDiff

theorem smooth_gradient (f : potentials) :
    ∃ K : Set Space, IsCompact K ∧ ∀ ε > (0:ℝ), ∃ g : potentials,
      ContDiff ℝ ∞ g.val ∧ ∀ x,
      ‖_root_.gradient (g-f).val x‖ ≤ K.indicator (fun _ => ε) x := by
  obtain ⟨c,k⟩ := test_regularity f
  have a := c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have d := a.continuous_fderiv one_ne_zero
  let K := cthickening 1 (tsupport (fderiv ℝ f.val))
  refine ⟨K,(k.fderiv ℝ).isCompact.cthickening,?_⟩
  intro ε pe
  obtain ⟨δ,pδ,hδ⟩ := Metric.uniformContinuous_iff.mp
    ((k.fderiv ℝ).uniformContinuous_of_continuous d) ε pe
  let r := min 1 δ
  have p : 0 < r := lt_min one_pos pδ
  let b : ContDiffBump (0 : Space) := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let v := b.normed volume ⋆[L,volume] f.val
  have cv : ContDiff ℝ ∞ v := b.hasCompactSupport_normed.contDiff_convolution_left L
    b.contDiff_normed a.continuous.locallyIntegrable
  let g : potentials := ⟨v,cv.of_le (by simp),b.hasCompactSupport_normed.convolution L k⟩
  refine ⟨g,cv,?_⟩
  intro x
  have e : fderiv ℝ v x =
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ f.val) x :=
    (k.hasFDerivAt_convolution_right L b.continuous_normed.locallyIntegrable a x).fderiv
  change ‖_root_.gradient (v-f.val) x‖ ≤ _
  rw [_root_.gradient,LinearIsometryEquiv.norm_map,fderiv_sub
    (cv.differentiable (by simp) x) (a.differentiable one_ne_zero x),e,← dist_eq_norm]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact ContDiffBump.dist_normed_convolution_le d.aestronglyMeasurable
      (fun y hy => (hδ (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _))).le)
  · have z (y) (hy : y ∈ ball x r) : fderiv ℝ f.val y = 0 := by
      by_contra hn
      have sy : y ∈ tsupport (fderiv ℝ f.val) := subset_closure hn
      apply hx
      exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
        ⟨y,sy,by rw [dist_comm]; exact (mem_ball.mp hy).trans_le (min_le_left _ _)⟩)
    rw [indicator_of_notMem hx,ContDiffBump.normed_convolution_eq_right
      (fun y hy => (z y hy).trans (z x (mem_ball_self p)).symm),dist_self]

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
