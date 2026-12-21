/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilSource
public import PlasmaLean.Design.CircularCoilRealization

/-! # Loop sources valued in a subspace of finite jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Set Filter Topology Real

def loopSpan (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) :=
  (Submodule.span ℝ {z : Jet K n | ∃ c, LoopOK K c ∧
    z = jet K n (filamentField μ 1 c 0 (2*π))}).topologicalClosure

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ} {V : Submodule ℝ (Jet K n)}

theorem loop_mem (incl : loopSpan K n μ ≤ V) (c : ℝ → Space) (ok : LoopOK K c) :
    jet K n (filamentField μ 1 c 0 (2*π)) ∈ V :=
  incl (subset_closure (Submodule.subset_span ⟨c,ok,rfl⟩))

instance jet_subspace (W : Submodule ℝ (Jet K n)) : NormedSpace ℝ ↥W :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Jet K n) W

def restrictedSource (incl : loopSpan K n μ ≤ V) (c : ℝ → Space) (ok : LoopOK K c) :
    Source V := by
  classical
  let s := loopSource n μ c ok
  let field : Space → V := fun v => if hv : v ∈ s.clearance then
    ⟨s.field v,loop_mem incl _ (ok.translate v hv)⟩ else 0
  refine ⟨s.curve,s.smooth,field,?_,s.clearance,s.safe⟩
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  apply s.cont.congr_of_eventuallyEq
  filter_upwards [s.safe] with v hv
  simp only [Function.comp_apply,field,dite_eq_left hv]

theorem restricted_field (incl : loopSpan K n μ ≤ V) (c : ℝ → Space) (ok : LoopOK K c)
    {v : Space} (hv : v ∈ (restrictedSource incl c ok).clearance) :
    ((restrictedSource incl c ok).field v : Jet K n) =
      jet K n (filamentField μ 1 (fun t => c t + v) 0 (2*π)) := by
  change v ∈ (loopSource n μ c ok).clearance at hv
  simp only [restrictedSource,dite_eq_left hv]
  rfl

def restrictedLoops (incl : loopSpan K n μ ≤ V) : Set (Source V) :=
  {s | ∃ c, ∃ ok : LoopOK K c, s = restrictedSource incl c ok}

theorem restricted_incident (incl : loopSpan K n μ ≤ V) (c : ℝ → Space) (ok : LoopOK K c) :
    ∃ w ∈ incident (restrictedLoops incl),
      (w : Jet K n) = jet K n (filamentField μ 1 c 0 (2*π)) := by
  let s := restrictedSource incl c ok
  refine ⟨s.field 0,⟨s,⟨c,ok,rfl⟩,rfl⟩,?_⟩
  simpa using restricted_field incl c ok (mem_of_mem_nhds s.safe)

end PlasmaLean.Circular.CoilControl
