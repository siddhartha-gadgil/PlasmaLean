/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentPole

/-! # A single-sheet representation through both sides of the boundary -/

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
variable (i : CurvedFace) {B : Space → Space} {V : Set Space}

theorem representation (out : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z)))
    (c : ContDiff ℝ 3 B) (vac : VacuumField V B) (tan : TangentTrace i.R i.z B)
    {y : Space} (hy : y ∈ V) (off : y ∉ range i.toTestFace.map) (v : Space) :
    -mass * ((core i.R i.z).indicator (fun x => ⟪B x,v⟫) y) +
      (∫ x in core i.R i.z, integrand B v y x) = -(mass * ⟪i.terminatingField B y,v⟫) := by
  let D := core i.R i.z
  have op : IsOpen D :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have hf : y ∉ frontier D := by
    intro h
    have g : y ∈ closure (core i.R i.z) := h.1
    rw [i.closure_core_eq out] at g
    exact h.2 (op.interior_eq.symm ▸ g.resolve_right off)
  have cont : Continuous (integrand B v y) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (regular c vac v (y,x) hy).continuousAt.comp (f := fun z : Space => (y,z))
      (continuousAt_const.prodMk continuousAt_id)
  have ig := (cont.continuousOn.integrableOn_compact (μ := volume) cp).mono_set subset_closure
  have cg := c.continuous.inner continuous_const (𝕜 := ℝ) (g := fun _ => v)
  have h := (density_cut op hf cg).add_const (∫ x in D, integrand B v y x)
  have o : IsOpen (range i.toTestFace.map)ᶜ :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl
  obtain ⟨δ,pδ,sub⟩ := Metric.isOpen_iff.mp (vac.isOpen.inter o) _ ⟨hy,off⟩
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pδ).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  have sep (q) : r ≤ ‖i.toTestFace.map q-y‖ := by
    by_contra! e
    exact (sub (show i.toTestFace.map q ∈ ball y δ by rw [mem_ball,dist_eq_norm]; exact e.trans rd)).2
      (mem_range_self _)
  have ga := core_gauss i out (FarAudit.axis_inside i out) cp
    (tensor_reg (c.of_le (by norm_num)) (pole univ y hr).cy v)
  rw [i.sheet_flux c.continuous tan hr sep] at ga
  have e := identity c vac hr ((ball_subset_ball rd.le).trans (sub.trans inter_subset_left)) v
  rw [funext e,integral_add (density_integrable y hr cg).integrableOn ig] at ga
  exact ga.symm

theorem across (out : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z)))
    (c : ContDiff ℝ 3 B) (vac : VacuumField V B) (tan : TangentTrace i.R i.z B)
    {y : Space} (hy : y ∈ V) (off : y ∉ range i.toTestFace.map) :
    response (core i.R i.z) B y =
      (core i.R i.z).indicator B y - i.terminatingField B y := by
  ext j
  have h := representation i out cp c vac tan hy off (coordVec j)
  change (∫ x in core i.R i.z, integrand B (coordVec j) y x) / mass =
    ((core i.R i.z).indicator B y) j - i.terminatingField B y j
  rw [div_eq_iff mass_pos.ne']
  by_cases m : y ∈ core i.R i.z
  · rw [indicator_of_mem m] at h ⊢
    simp [coordVec] at h ⊢
    linarith
  · rw [indicator_of_notMem m] at h ⊢
    simp [coordVec] at h ⊢
    linarith
end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
