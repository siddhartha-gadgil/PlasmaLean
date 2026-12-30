/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentSpan
public import PlasmaLean.Design.CircularMovingGraphIncidentPressure
public import PlasmaLean.Design.CircularMovingGraphCurrentPersistence

/-! # L¹ approximation of completed energy gradients in a bounded region -/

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

theorem L1_approx (u : gradientSpace U) {ε : ℝ} (pε : 0 < ε) :
    ∃ g : potentials, ∫ x in U, ‖_root_.gradient g.val x - u.val x‖ ≤ ε := by
  let ν := volume.restrict U
  have p : MemLp (fun _ : Space => (1:ℝ)) 2 ν := memLp_const _
  let h := p.toLp _
  have he : h =ᵐ[ν] (fun _ => (1:ℝ)) := p.coeFn_toLp
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp ((testMap_dense U) u)
    (ε / (‖h‖+1)) (by positivity)
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity)] at hg
  let v := (testMap U g - u).val
  let a := (Lp.memLp v).norm
  have ev : (⇑v) =ᵐ[ν] fun x => _root_.gradient g.val x - u.val x := by
    refine (Lp.coeFn_sub (testMap U g).val u.val).trans ?_
    filter_upwards [testVector_ae U g] with x hx
    exact congrArg (· - u.val x) hx
  have hx : ‖a.toLp _‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable]
  refine ⟨g,?_⟩
  calc
    _ = ⟪a.toLp _,h⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [a.coeFn_toLp,ev,he] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃,Real.inner_apply,mul_one]
    _ ≤ ‖a.toLp _‖ * ‖h‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖ * ‖h‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ ≤ ε := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans hg.le

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
