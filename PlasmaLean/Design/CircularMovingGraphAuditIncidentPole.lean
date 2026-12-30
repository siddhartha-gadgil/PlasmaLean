/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentResponse

/-! # Regularized source identity on the inside and outside of a sheet -/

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
theorem density_cut {D : Set Space} (op : IsOpen D) {y : Space}
    (off : y ∉ frontier D) {u : Space → ℝ} (c : Continuous u) :
    Tendsto (fun r => ∫ x in D, u x * -Newtonian.density y r x)
      (𝓝[>] 0) (𝓝 (-mass * D.indicator u y)) := by
  by_cases m : y ∈ D
  · rw [indicator_of_mem m]
    obtain ⟨δ,pδ,h⟩ := Metric.isOpen_iff.mp op _ m
    refine (density_limit y c).congr' ?_
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pδ).filter_mono nhdsWithin_le_nhds]
      with r hr rd
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have le : r ≤ ‖x-y‖ := le_of_not_gt fun l =>
      hx (h (by rw [mem_ball,dist_eq_norm]; exact l.trans rd))
    rw [density_zero hr le,neg_zero,mul_zero]
  rw [indicator_of_notMem m,mul_zero]
  have n : y ∈ (closure D)ᶜ := fun b => off ⟨b,fun h => m (interior_subset h)⟩
  obtain ⟨δ,pδ,h⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pδ).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  symm
  refine Eq.trans ?_ (show (∫ _ in D, (0:ℝ)) = 0 by simp)
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  have le : r ≤ ‖x-y‖ := le_of_not_gt fun l =>
    h (show x ∈ ball y δ by rw [mem_ball,dist_eq_norm]; exact l.trans rd) (subset_closure hx)
  simp [density_zero hr le]

theorem identity {B : Space → Space} (c : ContDiff ℝ 3 B)
    {V : Set Space} (vac : VacuumField V B)
    {y : Space} {r : ℝ} (p : 0 < r) (q : ball y r ⊆ V) (v x : Space) :
    fieldDiv (tensor B (pole univ y p).Y v) x =
      ⟪B x,v⟫ * -Newtonian.density y r x + integrand B v y x := by
  rw [full_div (c.differentiable (by norm_num) x)
    ((pole univ y p).cy.differentiable one_ne_zero x) (pole_curl y p x),pole_div]
  unfold integrand Newtonian.density
  by_cases h : x ∈ ball y r
  · rw [vanishes (vac.div_eq_zero _ (q h)) (vac.curl_eq_zero _ (q h)),
      vanishes (vac.div_eq_zero _ (q h)) (vac.curl_eq_zero _ (q h))]
  rw [(pole_outside univ y p (by rwa [mem_ball,dist_eq_norm,not_lt] at h)).2]
end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
