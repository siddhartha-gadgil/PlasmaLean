/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.Baire.CompleteMetrizable
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeRelease

/-! # Simultaneous observations on a countable basis of the edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

/-- Pressure departures on open subintervals in every window give
a dense open set of observation times on the pulse. -/
theorem dense_windows {A : Set ℝ}
    (h : ∀ a b : ℝ, 0 ≤ a → b ≤ 10 → a < b →
      ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ Ioo u v ⊆ A) :
    Dense ((Icc (0:ℝ) 10)ᶜ ∪ interior A) := by
  rw [dense_iff_inter_open]
  intro I o n
  by_cases q : I ⊆ Icc (0:ℝ) 10
  · have p := interior_maximal q o
    rw [interior_Icc] at p
    obtain ⟨a,b,ab,s⟩ := o.exists_Ioo_subset n
    obtain ⟨j,k⟩ := (Ioo_subset_Ioo_iff ab).mp (s.trans p)
    obtain ⟨u,v,ju,uv,vk,y⟩ := h a b j k ab
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr uv
    exact ⟨t,s (Ioo_subset_Ioo ju vk ht),Or.inr (interior_maximal y isOpen_Ioo ht)⟩
  obtain ⟨t,j,k⟩ := Set.not_subset.mp q
  exact ⟨t,j,Or.inl k⟩

/-- Local persistence on every basis patch gives one dense Gδ of
times with observations simultaneously in every edge neighborhood. -/
theorem all_patches {K : Set Space} {P : Set Space → ℝ → Prop}
    (m : ∀ A B, A ⊆ B → ∀ t, P A t → P B t)
    (h : ∀ A, IsOpen A → (A ∩ K).Nonempty → ∀ a b : ℝ, 0 ≤ a → b ≤ 10 → a < b →
      ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ ∀ t ∈ Ioo u v, P A t) :
    ∃ T : Set ℝ, IsGδ T ∧ Dense T ∧ ∀ t ∈ T, t ∈ Icc (0:ℝ) 10 →
      ∀ z ∈ K, ∀ U, IsOpen U → z ∈ U → P U t := by
  obtain ⟨B,c,_,b⟩ := TopologicalSpace.exists_countable_basis Space
  let L := {A ∈ B | (A ∩ K).Nonempty}
  have q : L.Countable := c.mono fun _ l => l.1
  let f (A : Set Space) := (Icc (0:ℝ) 10)ᶜ ∪ interior {t | P A t}
  have o (A) (_ : A ∈ L) : IsOpen (f A) := isClosed_Icc.isOpen_compl.union isOpen_interior
  have d (A) (hx : A ∈ L) : Dense (f A) := by
    apply dense_windows
    exact h A (b.isOpen hx.1) hx.2
  refine ⟨⋂ A ∈ L, f A,IsGδ.biInter q (fun A h => (o A h).isGδ),
    dense_biInter_of_isOpen o q d,?_⟩
  intro t ht a z hz U u j
  obtain ⟨V,v,x,y⟩ := b.exists_subset_of_mem_open j u
  have n := mem_iInter₂.mp ht V ⟨v,z,x,hz⟩
  exact m V U y t (interior_subset (n.resolve_left (not_not.mpr a)))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
