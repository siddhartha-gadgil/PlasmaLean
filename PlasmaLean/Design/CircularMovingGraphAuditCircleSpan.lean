/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleUniform

/-! # The uniform circle approximation for incident data and all dipole moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

variable {K : Set Space} [CompactSpace ↥K] {μ : ℝ} {n : ℕ}

private theorem frame (d : Space) :
    ∃ (u v : Space) (a : ℝ), LinearIndependent ℝ ![u,v] ∧ d = a • cross u v := by
  by_cases h : d = 0
  · refine ⟨coordVec 0,coordVec 2,0,basis ?_ ?_ ?_,?_⟩ <;> simp [coordVec,h]
  obtain ⟨u,v,hu,hv,ort,e⟩ := oriented (d := ‖d‖⁻¹ • d) (by simp [norm_smul,h])
  exact ⟨u,v,‖d‖,basis hu hv ort,by rw [e,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]⟩

/-- No independence, orientation or nonvanishing condition on the moment. -/
theorem dipoles (hp : 0 < μ) {y : Space} (hy : y ∉ K) (d : Space) :
    Span K μ (moment y d) := by
  obtain ⟨u,v,a,ind,rfl⟩ := frame d
  let V : Submodule ℝ (Jet K 0) := ⊤
  have incl : loopSpan K 0 μ ≤ V := le_top
  let W := Submodule.span ℝ (units K μ)
  let f := observe K 0 (jet K 0 (dipole μ y u v))
  have mem : f ∈ closure (W : Set C(↥K,Space)) :=
    observed incl (circle_span incl ⟨y,u,v,hy,ind⟩)
  let b := (-μ)⁻¹ * (a/π)
  refine ⟨b • f,?_,W.topologicalClosure.smul_mem b mem⟩
  intro x
  have ne : (x : Space) ≠ y := fun he => hy (he ▸ x.property)
  change b • observe K 0 _ x = _
  rw [values (smooth hy u v μ)]
  unfold b
  rw [← smul_smul,← normalization ne u v μ a,inv_smul_smul₀ (neg_ne_zero.mpr hp.ne')]

/-- Uniform closure in the space of fields on K, using precisely the hypotheses
on the incident field that the exterior reference construction provides. -/
theorem span (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} {H : Space → Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z) (hp : 0 < μ) :
    Span K μ H ∧ ∀ y ∉ K, ∀ d, Span K μ (moment y d) :=
  ⟨vacuum s out cp radius thin sc vac inc hp, fun _ hy => dipoles hp hy⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
