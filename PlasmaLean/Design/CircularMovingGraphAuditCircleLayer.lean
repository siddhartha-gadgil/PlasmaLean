/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWireSelection
public import PlasmaLean.Design.CircularMovingVacuumJet

/-! # The incident vacuum jet belongs to the closed span of circular unit currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

variable {K : Set Space} [CompactSpace ↥K] {μ : ℝ} {n : ℕ}

/-- A vacuum field across a closed thin solid torus is approximable using
round sources even in the jet topology, at every prescribed finite order.
The ambient jet subspace can be fixed beforehand. -/
theorem vacuum_circles {V : Submodule ℝ (Jet K n)}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} {H : Space → Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z) (hp : 0 < μ)
    {h : V} (hh : (h : Jet K n) = jet K n H) :
    h ∈ closure (Submodule.span ℝ (incident (circles incl)) : Set V) := by
  let _ : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let : CompleteSpace V := cl.completeSpace_coe
  obtain ⟨f,a,cc,cu,cv,ca,eq⟩ := s.incident_layer out cp radius thin sc vac inc hp
  have os : IsOpen (core s.R s.z) :=
    s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1 :=
    fun x hx => thin x (subset_closure (inc hx))
  have e := filament_layer incl cl (link_ok small) f cc cu cv ca hh os inc eq
  have link_mem := Submodule.subset_span (R := ℝ)
    (circle_incident incl (link_ok small) link_round)
  apply layer_approx (Submodule.smul_mem _ _ link_mem) e
  filter_upwards with z
  have scale : Continuous (fun b : V => a z • b) := (a z • ContinuousLinearMap.id ℝ V).continuous
  exact Set.MapsTo.closure (f := fun b : V => a z • b)
    (fun _ hb => Submodule.smul_mem _ _ hb) scale (circle_span incl (f z))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
