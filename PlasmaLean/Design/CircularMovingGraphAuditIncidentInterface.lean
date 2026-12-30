/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentAcross

/-! # The volume remainder is vacuum through the sheet -/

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
theorem close_zero {A V : Set Space} {E : Type} [TopologicalSpace E] [T2Space E] [Zero E]
    (op : IsOpen V) {g : Space → E} (c : ContinuousOn g V)
    (h : ∀ x ∈ V ∩ A, g x = 0) (m : ∀ x ∈ V ∩ (closure A)ᶜ, g x = 0) :
    ∀ x ∈ V, g x = 0 := by
  intro x hx
  by_cases a : x ∈ closure A
  · have := mem_closure_iff_nhdsWithin_neBot.mp a
    have k : Tendsto g (𝓝[A] x) (𝓝 (g x)) :=
      ((c.continuousAt (op.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique k (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds hx)]
      with y hy my using (h y ⟨my,hy⟩).symm
  exact m x ⟨hx,a⟩

theorem vacuum_through {A V : Set Space} {g : Space → Space}
    (op : IsOpen V) (c : ContDiffOn ℝ 2 g V)
    (h : VacuumField (V ∩ A) g) (m : VacuumField (V ∩ (closure A)ᶜ) g) :
    VacuumField V g := by
  have p : ContinuousOn (fderiv ℝ g) V :=
    fun x hx => ((c.contDiffAt (op.mem_nhds hx)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have d : Continuous divOp := by unfold divOp; fun_prop
  have u : Continuous curlOp := by unfold curlOp; fun_prop
  exact ⟨op,c,close_zero op (d.comp_continuousOn p) h.div_eq_zero m.div_eq_zero,
    close_zero op (u.comp_continuousOn p) h.curl_eq_zero m.curl_eq_zero⟩

theorem vacuum_congr {V : Set Space} {A B : Space → Space}
    (h : VacuumField V A) (e : EqOn B A V) : VacuumField V B := by
  have eq (x) (hx : x ∈ V) : B =ᶠ[𝓝 x] A := Filter.mem_of_superset (h.isOpen.mem_nhds hx) e
  refine ⟨h.isOpen,h.contDiffOn.congr e,?_,?_⟩
  · intro x hx
    rw [fieldDiv,(eq x hx).fderiv_eq]
    exact h.div_eq_zero x hx
  intro x hx
  rw [fieldCurl,(eq x hx).fderiv_eq]
  exact h.curl_eq_zero x hx
end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
