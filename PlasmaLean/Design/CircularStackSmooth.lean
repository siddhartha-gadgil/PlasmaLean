/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPressure

/-! # Restriction to tests coming from the shape kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow


variable {T Z : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Use only finite combinations of the available dipole traces. -/
def traceSpan (p : Z → T) := Submodule.span ℝ (range p)

def traceGen (p : Z → T) (z : Z) : traceSpan p :=
  ⟨p z,Submodule.subset_span (mem_range_self z)⟩

theorem traceGen_total (p : Z → T) (q : traceSpan p →L[ℝ] ℝ)
    (ann : ∀ z, q (traceGen p z) = 0) : q = 0 := by
  have h : traceSpan p ≤ q.ker.map (traceSpan p).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact ⟨traceGen p z,ann z,rfl⟩
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨u,hu,e⟩ := h t.property
  have et : u = t := Subtype.ext e
  exact et ▸ (show q u = 0 from hu)

/-- For one scalar pairing the required value is either zero or can be
reached by a single rescaled generator. -/
theorem traceGen_match (p : Z → T) (q : T →ₗ[ℝ] ℝ)
    (test : T) (ann : (∀ z, q (p z) = 0) → q test = 0) :
    ∃ t : traceSpan p, q test = q t := by
  by_cases h : ∀ z, q (p z) = 0
  · exact ⟨0,by simp [ann h]⟩
  push Not at h
  obtain ⟨z,nz⟩ := h
  refine ⟨(q test / q (p z)) • traceGen p z,?_⟩
  change q test = q ((q test / q (p z)) • p z)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nz]

end PlasmaLean.Circular.CoilControl
