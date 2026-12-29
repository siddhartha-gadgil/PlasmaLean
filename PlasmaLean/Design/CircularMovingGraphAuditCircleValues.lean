/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleLayer

/-! # The uniform closure of the fields of actual circular unit filaments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

variable {K : Set Space} [CompactSpace ↥K] {μ : ℝ} {n : ℕ}

/-- Evaluate a continuous jet at derivative order zero. -/
def observe (K : Set Space) (n : ℕ) : Jet K n →L[ℝ] C(↥K, Space) :=
  (ContinuousLinearMap.compLeftContinuous ℝ ↥K
    (continuousMultilinearCurryFin0 ℝ Space Space).toContinuousLinearMap).comp
      (ContinuousLinearMap.proj 0)

omit [CompactSpace ↥K] in
theorem values {F : Space → Space} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) (x : K) :
    observe K n (jet K n F) x = F x := by
  change jet K n F 0 x 0 = _
  rw [jet_apply sm]
  exact iteratedFDeriv_zero_apply _

/-- Unit currents in smooth embedded circles missing the whole compact set. -/
def units (K : Set Space) (μ : ℝ) : Set C(↥K, Space) :=
  {f | ∃ c : ℝ → Space, LoopOK K c ∧ Round c ∧
    ∀ x : K, f x = filamentField μ 1 c 0 (2*π) x}

/-- A statement about the restrictions, with no regularity demanded outside K. -/
def Span (K : Set Space) (μ : ℝ) (F : Space → Space) : Prop :=
  ∃ f : C(↥K, Space), (∀ x : K, f x = F x) ∧
    f ∈ closure (Submodule.span ℝ (units K μ) : Set C(↥K, Space))

theorem observed {V : Submodule ℝ (Jet K n)} (incl : loopSpan K n μ ≤ V)
    {h : V} (mem : h ∈ closure (Submodule.span ℝ (incident (circles incl)) : Set V)) :
    observe K n (h : Jet K n) ∈
      closure (Submodule.span ℝ (units K μ) : Set C(↥K, Space)) := by
  let L := (observe K n).comp V.subtypeL
  have inc : Submodule.span ℝ (incident (circles incl)) ≤
      (Submodule.span ℝ (units K μ)).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨c,ok,rfl,rd⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨c,ok,rd,fun x => ?_⟩
    let s := restrictedSource incl c ok
    change observe K n (s.field 0 : Jet K n) x = _
    have e : (s.field 0 : Jet K n) = jet K n (filamentField μ 1 c 0 (2*π)) := by
      simpa [s] using restricted_field incl c ok (mem_of_mem_nhds s.safe)
    rw [e]
    exact values (ok.smooth μ 1) x
  have maps : MapsTo L (Submodule.span ℝ (incident (circles incl)) : Set V)
      (Submodule.span ℝ (units K μ) : Set C(↥K, Space)) := fun _ ha => inc ha
  exact maps.closure L.continuous mem

/-- The incident part of the circle approximation theorem, in the uniform norm. -/
theorem vacuum (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} {H : Space → Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z) (hp : 0 < μ) :
    Span K μ H := by
  let V : Submodule ℝ (Jet K 0) := ⊤
  let h : V := ⟨jet K 0 H, Submodule.mem_top⟩
  have incl : loopSpan K 0 μ ≤ V := le_top
  have cl : IsClosed (V : Set (Jet K 0)) := isClosed_univ
  have mem := vacuum_circles incl cl s out cp radius thin sc vac inc hp (h := h) rfl
  refine ⟨_, values (n := 0) (F := H) ?_, observed incl mem⟩
  exact fun x hx => (vac.analyticOnNhd x (sc (subset_closure (inc hx)))).contDiffAt

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
