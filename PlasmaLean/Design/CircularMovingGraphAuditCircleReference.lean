/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleSpace
public import PlasmaLean.Design.CircularMovingGraphAuditCircleLink
public import PlasmaLean.Design.CircularMovingGraphReferenceExterior

/-! # The incident part of the constructed reference field lies in the closed circle span -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

/-- Uniform approximation, phrased intrinsically in the closed subspace X. -/
theorem intrinsic {K : Set Space} [CompactSpace ↥K] {μ : ℝ}
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} {H : Space → Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z) (hp : 0 < μ) :
    InX K μ H ∧ ∀ y ∉ K, ∀ d, InX K μ (moment y d) := by
  have h := span s out cp radius thin sc vac inc hp
  exact ⟨h.1.intrinsic,fun y hy d => (h.2 y hy d).intrinsic⟩

open Metric Stress RotationSeries

/-- The exterior decomposition and both assertions about the intrinsic span
hold for the very same compact set and incident field. -/
theorem reference (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (po : ∀ a u, 0 < o.R a u)
    (thin : ∀ y ∈ closure (core o.R o.z), infDist y mirrorAxis < 1)
    {D : Set Space} (vac : VacuumField D o.Y)
    (sub : range o.toTestFace.map ⊆ D)
    (zero : poloidalPeriod o.Y o.R o.z 0 = 0)
    {i : CurvedFace} {p q μ l σ : ℝ} (hp : 0 < μ) (h : CoerciveShells i p q μ l o D σ) :
    ∃ (K : Set Space) (H I : Space → Space) (a : HarmonicSide (core o.R o.z)ᶜ)
      (s : CurvedFace) (O : Set Space),
      IsCompact K ∧ closure (core o.R o.z) ⊆ interior K ∧
      Reference19 (core o.R o.z)ᶜ (interior K) H ∧
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      EqOn H (I + a.Y) (core o.R o.z)ᶜ ∧
      (∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0) ∧
      (∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) ∧
      s.Outward (core s.R s.z) ∧ IsCompact (closure (core s.R s.z)) ∧
      (∀ a u, 0 < s.R a u) ∧
      (∀ y ∈ closure (core s.R s.z), infDist y mirrorAxis < 1) ∧
      closure (core s.R s.z) ⊆ O ∧ VacuumField O I ∧ K ⊆ core s.R s.z ∧
      InX K μ I ∧ ∀ y ∉ K, ∀ d, InX K μ (moment y d) := by
  obtain ⟨K,H,I,a,s,O,hK,subK,ref,lp,eq,maxwell,tr,out,cp,r,th,sc,v,inc⟩ :=
    reference_exterior o oo po thin vac sub zero h
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  exact ⟨K,H,I,a,s,O,hK,subK,ref,lp,eq,maxwell,tr,out,cp,r,th,sc,v,inc,
    intrinsic s out cp r th sc v inc hp⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
