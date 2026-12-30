/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentCompletion
public import PlasmaLean.Design.CircularMovingGraphAuditCircleReference

/-! # The compact sets and incident field of the circle-span test -/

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

open CircleAudit

/-- After fixing the germ, choose any compact set K in the auxiliary torus K'
of the circle-span argument. Both assertions hold in the intrinsic space. -/
theorem Germ.span {i : CurvedFace} {D N : Set Space} {I : Space → Space}
    {a : HarmonicSide (core i.R i.z)ᶜ} (g : Germ i D N I a)
    {K : Set Space} [CompactSpace ↥K] {μ : ℝ} (pμ : 0 < μ)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (p : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), infDist x mirrorAxis < 1)
    (inside : closure (core s.R s.z) ⊆ core i.R i.z ∪ N)
    (sub : K ⊆ core s.R s.z) :
    InX K μ I ∧ ∀ y ∉ K, ∀ d, InX K μ (CircleAudit.moment y d) :=
  intrinsic s out cp p thin inside g.vac sub pμ

end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
