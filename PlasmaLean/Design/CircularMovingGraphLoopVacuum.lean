/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVacuumLimit
public import PlasmaLean.Design.CircularMovingCoilVacuum
public import PlasmaLean.Design.CircularCoilVacuum
public import PlasmaLean.Design.CircularCoilRestricted

/-! # Vacuum fields represented by the closed span of loop jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Fields Filter Topology Vacuum CoilControl Real
open scoped Classical


variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}

/-- Evaluation of the zeroth order jet on the observation set. -/
def value_operator (x : ↥K) : Jet K n →L[ℝ] Space :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space) Space 0).comp
    ((ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj (0 : Fin (n+1))))

/-- The physical field on the observation set, extended by zero elsewhere. -/
def loop_field (z : loopSpan K n μ) (x : Space) : Space :=
  if hx : x ∈ K then jetValue z.val ⟨x,hx⟩ else 0

theorem loop_field_eval (z : loopSpan K n μ) (x : ↥K) :
    loop_field z x = jetValue z.val x := by
  simp [loop_field,x.property]

theorem loop_field_point (x : Space) (hx : x ∈ K) :
    ∃ R : loopSpan K n μ →L[ℝ] Space, ∀ z, R z = loop_field z x :=
  ⟨(value_operator ⟨x,hx⟩).comp (loopSpan K n μ).subtypeL,
    fun z => (loop_field_eval z ⟨x,hx⟩).symm⟩

omit [CompactSpace ↥K] in
private theorem finite_loop_vacuum {z : Jet K n}
    (h : z ∈ Submodule.span ℝ {a : Jet K n | ∃ c, LoopOK K c ∧
      a = jet K n (filamentField μ 1 c 0 (2*π))}) :
    ∃ B, VacuumField (interior K) B ∧ ∀ x : ↥K, B x = jetValue z x := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c,hc,rfl⟩ := ha
    obtain ⟨s,v⟩ := filament_vacuum (γ := fun _ : Fin 1 => c) μ (fun _ => 1) (fun _ => hc)
    simp only [Fin.sum_univ_one] at v
    exact ⟨_,v.mono isOpen_interior (interior_subset.trans s),
      fun x => (jetValue_vacuum v s n x).symm⟩
  | zero => exact ⟨_,VacuumField.zero isOpen_interior,fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨B,v,e⟩ := hx
    obtain ⟨C,w,f⟩ := hy
    refine ⟨_,v.add w,fun p => ?_⟩
    change B p + C p = value_operator p (x+y)
    rw [map_add,e,f]
    rfl
  | smul r x _ hx =>
    obtain ⟨B,v,e⟩ := hx
    refine ⟨_,v.smul r,fun p => ?_⟩
    change r • B p = value_operator p (r • x)
    rw [map_smul,e]
    rfl

private theorem seq_extract {E : Type} [NormedAddCommGroup E] {S : Set E} {x : E}
    (m : x ∈ closure S) : ∃ u : ℕ → E, (∀ j, u j ∈ S) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit.mp m

/-- Uniform convergence at order zero suffices, including for order-zero jets. -/
theorem loop_field_vacuum (z : loopSpan K n μ) :
    VacuumField (interior K) (loop_field z) := by
  let S := Submodule.span ℝ {a : Jet K n | ∃ c, LoopOK K c ∧
    a = jet K n (filamentField μ 1 c 0 (2*π))}
  obtain ⟨u,hu,lim⟩ := seq_extract (E := Jet K n) (x := z.val) (S := S)
    (show z.val ∈ closure (S : Set (Jet K n)) from z.property)
  choose B v e using fun j => finite_loop_vacuum (μ := μ) (hu j)
  apply vacuum_limit v
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  have c := ContinuousMap.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp lim 0)
  filter_upwards [Metric.tendstoUniformly_iff.mp c ε p] with j hj x hx
  let y : ↥K := ⟨x,interior_subset hx⟩
  change dist (loop_field z y) (B j y) < ε
  rw [loop_field_eval,e]
  exact (continuousMultilinearCurryFin0 ℝ Space Space).isometry.dist_eq _ _ |>.trans_lt (hj y)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
