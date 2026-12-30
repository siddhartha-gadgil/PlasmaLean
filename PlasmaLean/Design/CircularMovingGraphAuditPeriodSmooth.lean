/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodAverage

/-! # Classical correction limits along compact loops -/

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

theorem uniform_approx {U : Set Space} (u : gradientSpace U) [IsFiniteMeasure (volume.restrict U)]
    {V K : Set Space} {W : Space → Space} (c : ContinuousOn W V)
    (a : ∀ᵐ x ∂volume.restrict U, x ∈ V → W x = u.val x)
    (o : IsOpen V) (v : V ⊆ U) (k : IsCompact K) (s : K ⊆ V) {ε : ℝ} (pe : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ ∀ x ∈ K, ‖_root_.gradient f x-W x‖ ≤ ε := by
  obtain ⟨r,p,h⟩ := k.exists_cthickening_subset_open o s
  obtain ⟨δ,pδ,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((k.cthickening (r:=r)).uniformContinuousOn_of_continuous (c.mono h)) (ε/2) (half_pos pe)
  let b : ContDiffBump (0 : Space) :=
    ⟨min r δ / 2,min r δ,half_pos (lt_min p pδ),half_lt_self (lt_min p pδ)⟩
  obtain ⟨B,m⟩ := b.hasCompactSupport_normed.exists_bound_of_continuous
    (b.continuous_normed (μ:=volume))
  let C := |B|+1
  have pc : 0 < C := by unfold C; positivity
  have bm (y) : ‖b.normed volume y‖ ≤ C :=
    (m y).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨g,z⟩ := L1_approx u (div_pos (half_pos pe) pc)
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  obtain ⟨cg,kg⟩ := test_regularity g
  refine ⟨b.normed volume ⋆[L,volume] g.val,
    b.hasCompactSupport_normed.contDiff_convolution_left L b.contDiff_normed
      cg.continuous.locallyIntegrable,?_⟩
  intro x hx
  have near : ball x b.rOut ⊆ cthickening r K := fun y hy =>
    thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
      ⟨x,hx,(mem_ball.mp hy).trans_le (min_le_left _ _)⟩)
  refine (average_error u g b x (W x) (ε:=ε/2) pc bm (near.trans (h.trans v)) ?_).trans ?_
  · filter_upwards [a] with y hy m
    rw [← hy (h (near m)),← dist_eq_norm]
    exact (hδ _ (near m) _ (self_subset_cthickening K hx)
      ((mem_ball.mp m).trans_le (min_le_right _ _))).le
  · rw [le_div_iff₀' pc] at z
    linarith

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
