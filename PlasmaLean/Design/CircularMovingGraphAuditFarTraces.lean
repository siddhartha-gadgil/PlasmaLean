/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarDecay

/-! # Cubic decay of both the reference and corrected exterior field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary
open InnerProductSpace Module
open scoped Laplacian
namespace FarAudit
/-- The far-field conclusion of the coil theorem, for its actual traces and
incident jet. The auxiliary surface is the enclosing torus already used for
the approximation by circles. -/
theorem corrected {K : Set Space} {n : ℕ} {l : ℝ} {j : Jet K n} {a b d e : AnglePoint → Space}
    (t : TraceVacuum l j a b d e) {G : Set Space} {I : Space → Space}
    (vac : VacuumField G I) (sub : K ⊆ G) (ej : j = jet K n I)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (inc : K ⊆ core s.R s.z) :
    Decay t.correction.u t.correction.Y := by
  have ih := t.inside.trans interior_subset
  have edge : range (Forms.torusMap t.S t.w) ⊆ G := fun _ h => sub (t.dom.outside h).2
  refine far t.dom.oo t.correction t.finite ?_ s out cp
    (subset_closure.trans (ih.trans inc))
  refine zero_charge t.dom.outer t.dom.oo t.dom.co vac (ih.trans sub) edge t.correction ?_
  intro q
  have eq := t.trace₄ q
  have ev (x : ↥K) : jetValue j x = I x := by rw [ej,jetValue_vacuum vac sub]
  rw [ev] at eq
  rw [eq]
  exact t.tangent₄ q

/-- The same estimates hold for the initial incident-field splitting on a
single face. Neither coercivity nor the presence of a second face is needed. -/
theorem incident (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    (a : HarmonicSide (core s.R s.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core s.R s.z)ᶜ))
    {G : Set Space} {I : Space → Space} (vac : VacuumField G I)
    (sub : closure (core s.R s.z) ⊆ G)
    (eq : ∀ q, s.Y (s.toTestFace.map q) = I (s.toTestFace.map q) + a.Y (s.toTestFace.map q)) :
    Decay a.u a.Y := by
  have op : IsOpen (core s.R s.z) :=
    s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have edge : range s.toTestFace.map ⊆ G := by
    apply Subset.trans _ sub
    rw [s.closure_core_eq out]
    exact subset_union_right
  refine far op a ma ?_ s out cp Subset.rfl
  refine zero_charge s.emb op cp vac sub edge a ?_
  intro q
  exact ⟨s.V q,(s.components.2 q).trans (eq q)⟩
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
