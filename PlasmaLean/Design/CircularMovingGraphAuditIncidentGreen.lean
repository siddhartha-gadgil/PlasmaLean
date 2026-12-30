/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentGerm
public import PlasmaLean.Design.CircularMovingLoadRiesz
public import PlasmaLean.Design.CircularMovingPulledEnergy

/-! # The incidence Neumann identity with outward plasma orientation -/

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

variable {i : CurvedFace} {D N : Set Space} {I : Space → Space}
    {a : HarmonicSide (core i.R i.z)ᶜ}

theorem Germ.approx (g : Germ i D N I a) :
    ∃ M : gradientSpace (core i.R i.z)ᶜ, M.val =ᵐ[volume.restrict (core i.R i.z)ᶜ] a.Y := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have eq : _root_.gradient a.u =ᵐ[volume.restrict (core i.R i.z)ᶜ] a.Y := by
    filter_upwards [ae_restrict_mem op.isClosed_compl.measurableSet] with x hx
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left,a.grad x hx]
  have m := (memLp_congr_ae eq).mpr (g.finite.restrict _)
  exact ⟨⟨_,decaying_gradient_mem a.cu a.decay m⟩,m.coeFn_toLp.trans eq⟩

/-- Minus the integral of the inward normal component. -/
def datum (i : CurvedFace) (I : Space → Space) (φ : Space → ℝ) : ℝ :=
  -∫ q, φ (i.toTestFace.map q) * flux i I q ∂cellMeasure

theorem Germ.green (g : Germ i D N I a)
    (out : i.Outward (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z)))
    (φ : Space → ℝ) (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪a.Y x,_root_.gradient φ x⟫) = datum i I φ := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have hq (q) : ⟪a.Y (i.toTestFace.map q),i.N q⟫ = -⟪I (i.toTestFace.map q),i.N q⟫ := by
    have t := i.normal q (i.V q)
    rw [i.components.2 q,g.eq (g.surface (mem_range_self q)),Pi.add_apply,inner_add_left] at t
    exact eq_neg_of_add_eq_zero_right t
  refine Eq.trans ?_ ((exterior_gauss i out (FarAudit.axis_inside i out) cp
    (c.smul a.cy) k.smul_right).trans ?_)
  · apply setIntegral_congr_fun op.isClosed_compl.measurableSet
    intro x hx
    dsimp only
    change _ = fieldDiv (fun y => φ y • a.Y y) x
    rw [real_inner_comm,inner_gradient_left,fieldDiv_smul (c.differentiable one_ne_zero x)
      (a.cy.differentiable one_ne_zero x),a.harm x hx,mul_zero]
    simp [QSRank.along]
  · rw [datum,← integral_neg]
    congr 1
    funext q
    rw [SmoothBoundary.flux,SmoothBoundary.flux,Pi.smul_apply',real_inner_smul_left,hq q]
    ring

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
