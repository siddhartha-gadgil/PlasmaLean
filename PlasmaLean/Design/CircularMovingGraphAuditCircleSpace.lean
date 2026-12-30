/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleSpan
public import PlasmaLean.Design.CircularMovingGraphLoopVacuum

/-! # The intrinsic closed subspace of continuous fields vacuum in the interior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

variable {K : Set Space} [CompactSpace ↥K] {μ : ℝ} {n : ℕ}

/-- The fields have continuous values on all of K, with the vacuum equations
imposed in its interior only. -/
def X (K : Set Space) : Submodule ℝ C(↥K, Space) where
  carrier := {f | ∃ B, VacuumField (interior K) B ∧ ∀ x : ↥K, B x = f x}
  zero_mem' := ⟨_,VacuumField.zero isOpen_interior, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨B,v,h⟩ ⟨D,w,e⟩
    exact ⟨_,v.add w,fun x => congrArg₂ (· + ·) (h x) (e x)⟩
  smul_mem' := by
    rintro r f ⟨B,v,h⟩
    exact ⟨_,v.smul r,fun x => congrArg (r • ·) (h x)⟩

theorem closed : IsClosed (X K : Set C(↥K,Space)) := by
  classical
  apply isClosed_of_closure_subset
  intro f mem
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp mem
  choose B v e using (show ∀ j, ∃ B, VacuumField (interior K) B ∧ ∀ x : ↥K, B x = u j x from hu)
  let F := fun x : Space => if h : x ∈ K then f ⟨x,h⟩ else 0
  have ef : ∀ x : ↥K, F x = f x := fun x => by simp [F,x.property]
  refine ⟨F,vacuum_limit v ?_,ef⟩
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  have c := ContinuousMap.tendsto_iff_tendstoUniformly.mp lim
  filter_upwards [Metric.tendstoUniformly_iff.mp c ε ep] with j hj x hx
  let y : ↥K := ⟨x,interior_subset hx⟩
  change dist (F y) (B j y) < ε
  rw [ef,e]
  exact hj y

omit [CompactSpace ↥K] in
theorem units_mem : units K μ ⊆ (X K : Set C(↥K, Space)) := by
  rintro f ⟨c,hc,_,e⟩
  obtain ⟨s,v⟩ := filament_vacuum (γ := fun _ : Fin 1 => c) μ (fun _ => 1) (fun _ => hc)
  simp only [Fin.sum_univ_one] at v
  exact ⟨_,v.mono isOpen_interior (interior_subset.trans s),fun x => (e x).symm⟩

/-- The closed linear span inside the vacuum-field subspace itself. -/
def InX (K : Set Space) (μ : ℝ) (H : Space → Space) : Prop :=
  ∃ f : X K, (∀ x : ↥K, (f : C(↥K,Space)) x = H x) ∧
    f ∈ closure (Submodule.span ℝ ((X K).subtype ⁻¹' units K μ) : Set (X K))

theorem Span.intrinsic {H : Space → Space} (h : Span K μ H) : InX K μ H := by
  obtain ⟨f,e,m⟩ := h
  have inc : Submodule.span ℝ (units K μ) ≤ X K := Submodule.span_le.mpr units_mem
  have mem : f ∈ X K := closure_minimal (show (Submodule.span ℝ (units K μ) :
    Set C(↥K,Space)) ⊆ X K from inc) closed m
  refine ⟨⟨f,mem⟩,e,?_⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,mem_preimage]
  change f ∈ closure (Submodule.map (X K).subtype
    (Submodule.span ℝ ((X K).subtype ⁻¹' units K μ)) : Set C(↥K,Space))
  have sub : units K μ ⊆ range (X K).subtype := fun g hg => ⟨⟨g,units_mem hg⟩,rfl⟩
  rw [Submodule.map_span,image_preimage_eq_inter_range,inter_eq_self_of_subset_left sub]
  exact m

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
