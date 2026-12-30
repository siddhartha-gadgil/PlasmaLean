/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodSides

/-! # The meridional period of a regular representative of a completed gradient -/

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

theorem Approach.period {i : CurvedFace} {U V : Set Space} (o : Approach i U)
    [IsFiniteMeasure (volume.restrict U)] (u : gradientSpace U)
    {W : Space → Space} (c : Continuous W)
    (a : ∀ᵐ x ∂volume.restrict U, x ∈ V → W x = u.val x) (p : IsOpen V)
    (m : range i.toTestFace.map ⊆ V) : Stress.ZeroPeriod i.toTestFace.map W := by
  intro ψ
  let X := fun t y : ℝ => i.tube (t,(y,ψ))
  let Y := fun t y : ℝ => fderiv ℝ i.tube (t,(y,ψ)) (0,(1,0))
  have sm : ContDiff ℝ 1 i.tube := (i.tube_analytic i.normal_analytic).contDiff
  have dd (t y) : HasDerivAt (X t) (Y t y) y :=
    (sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ t).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ ψ)))
  let F := fun t => ∫ y in (0:ℝ)..2*π, ⟪W (X t y),Y t y⟫
  have hF : Continuous F := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have d : Continuous (fun z : ℝ × ℝ => (z.1,(z.2,ψ))) := by fun_prop
    exact (c.comp (sm.continuous.comp d)).inner
      (((sm.continuous_fderiv one_ne_zero).comp d).clm_apply continuous_const)
  obtain ⟨L,aL,sL,hL⟩ := o
  have z : F =ᶠ[L] (fun _ => 0) := by
    filter_upwards [hL,(includes i p m).filter_mono sL] with t ht mt
    have ct : ContDiff ℝ 1 (X t) := sm.comp
      (show ContDiff ℝ 1 (fun y : ℝ => (t,(y,ψ))) by fun_prop)
    have d : X t 0 = X t (2*π) := by
      simpa [X] using (i.tube_per (2*π,0) (.inl rfl) (t,(0,ψ))).symm
    have e (y) := (dd t y).deriv
    unfold F
    simp_rw [← e]
    exact loop_zero u (V:=interior U ∩ V) c.continuousOn
      (a.mono fun x hx h => hx h.2) (isOpen_interior.inter p)
      (inter_subset_left.trans interior_subset) ct d (fun y _ => ⟨ht _,mt _⟩)
  have l : F 0 = 0 := tendsto_nhds_unique ((hF.tendsto 0).mono_left sL)
    (tendsto_const_nhds.congr' z.symm)
  refine Eq.trans ?_ l
  apply intervalIntegral.integral_congr
  intro y _
  have eq : X 0 = fun t => i.toTestFace.map (t,ψ) := by
    funext t
    simp [X,CurvedFace.tube,CurvedFace.ray]
  have d : HasDerivAt (X 0) (fderiv ℝ i.toTestFace.map (y,ψ) (1,0)) y := by
    rw [eq]
    have line : HasDerivAt (fun t => (t,ψ)) ((1,0) : Plane) y :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ ψ)
    exact (i.ak (y,ψ) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt y line
  dsimp only
  rw [d.unique (dd 0 y),eq]

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
