/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodNormal
public import PlasmaLean.Design.CircularMovingGraphReferenceExterior

/-! # Auxiliary regions inside the incident germ for the reference family -/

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
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

/-- The auxiliary regions used for the span and coil arguments can be chosen
inside the incident germ. Every wall supplied by the smaller shell family
also lies in the interior of the first region. -/
theorem auxiliary {Z N : Set Space} {I : Space → Space}
    {a : HarmonicSide (core o.R o.z)ᶜ} {σ : ℝ}
    (out : o.Outward (core o.R o.z))
    (thin : ∀ x ∈ closure (core o.R o.z), infDist x mirrorAxis < 1)
    (g : IncidentAudit.Germ o Z N I a)
    (h : CoerciveShells i p q μ l o Z σ) :
    ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
      let K := closure (core A c)
      IsCompact K ∧ closure (core o.R o.z) ⊆ interior K ∧
      (∀ x ∈ K, infDist x mirrorAxis < 1) ∧ LoopOK K link ∧
      (∃ s : CurvedFace, s.Outward (core s.R s.z) ∧ IsCompact (closure (core s.R s.z)) ∧
        (∀ a u, 0 < s.R a u) ∧
        (∀ x ∈ closure (core s.R s.z), infDist x mirrorAxis < 1) ∧
        closure (core s.R s.z) ⊆ core o.R o.z ∪ N ∧ K ⊆ core s.R s.z) ∧
      ∃ V : Set Space, IsOpen V ∧ range o.toTestFace.map ⊆ V ∧ V ⊆ N ∧ V ⊆ interior K ∧
        CoerciveShells i p q μ l o V σ ∧
        ∀ R z, WallShell o.toClockFace V R z → closure (core R z) ⊆ interior K := by
  obtain ⟨S,w,_,_,_,_,_,_,_,shell,_,s,os,rs,cs,ins,ts,A,c,e,an,cp,inc,nest,sm,link',
    V,ov,sv,vn,va,hv,bnd⟩ :=
    (h.restrict g.inD).layer_room out g.openN g.surface thin 1 one_pos
  have oa : IsOpen (core A c) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have incl := interior_maximal (subset_closure (s := core A c)) oa
  refine ⟨A,c,e,an,cp,nest.trans incl,sm,link',⟨s,os,cs,rs,ts,?_,inc⟩,
    V,ov,sv,vn,va.trans incl,hv,fun R z hz => (bnd R z hz).trans incl⟩
  intro x m
  by_cases mx : x ∈ core o.R o.z
  · exact Or.inl mx
  · exact Or.inr (shell.shell ⟨subset_closure (ins m),mx⟩)

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
