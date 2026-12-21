/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleMount
public import PlasmaLean.Design.CircularBundleClosed
public import PlasmaLean.Design.CircularBundleWeak

/-! # Inverse-radius windings as sources in the incident field space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric

theorem Round.mount {c : ℝ → Space} (h : Round c) : ∃ m : Mount, c = m.line := by
  obtain ⟨y,u,v,r,hp,hu,hv,ho,e⟩ := h
  exact ⟨⟨y,u,v,r,hp,hu,hv,ho⟩,e⟩

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ} {V : Submodule ℝ (Jet K n)}

namespace Mount
variable (m : Mount)

theorem mean_mem (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {ρ : ℝ} (clear : m.Clear K ρ) : m.meanJet K n μ ρ ∈ V := by
  refine diskMean_mem (V := V) (R := m.R) (ρ := ρ) (g := fun p => jet K n (m.field μ p)) cl ?_
  intro p hp
  exact loop_mem incl _ (m.valid clear hp)

def response (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n))) (ρ : ℝ) : V := by
  classical
  exact if h : m.Clear K ρ then ⟨_,m.mean_mem incl cl h⟩ else 0

theorem response_eq (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {ρ : ℝ} (clear : m.Clear K ρ) :
    (m.response incl cl ρ : Jet K n) = m.meanJet K n μ ρ := by
  simp [response,clear]

end Mount

theorem clearance_all {N : ℕ} {m : Fin N → Mount}
    (ok : ∀ i, LoopOK K (m i).line)
    (sep : Pairwise (fun i j => Disjoint (range (m i).line) (range (m j).line))) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
      Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) := by
  have h : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ρ < (m i).R :=
    eventually_all.mpr fun i => (eventually_lt_nhds (m i).pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [wire_clearance ok sep,h,self_mem_nhdsWithin] with ρ hc hr hp
  exact ⟨fun i => ⟨hp,hr i,hc.1 i⟩,hc.2⟩

end PlasmaLean.Circular.CoilControl
