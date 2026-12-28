/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchoredSelector

/-! # Inserting two additional exact cuts into the nested observation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Bath.Burn.Retain Contract
open scoped NNReal RealInnerProductSpace

namespace Cuts

variable {X Y A O E B W : Set Space} {U : ℝ → Set Space}

/-- The two marked open cells occur at their exact positive volume
fractions strictly below the inner pressure face. -/
structure Anchors (X Y A E : Set Space) (U : ℝ → Set Space) : Prop where
  positive : 0 < volume.real X
  middle : volume.real X < volume.real Y
  inner : volume.real Y < volume.real A
  first : U (volume.real X / volume.real E) = X
  second : U (volume.real Y / volume.real E) = Y

/-- Both new radii lie in the range of the physical transport tests. -/
theorem Anchors.radii (m : Anchors X Y A E U) (n : Nested A O E B U) :
    volume.real X / volume.real E ∈ Ioc (0:ℝ) 1 ∧
    volume.real Y / volume.real E ∈ Ioc (0:ℝ) 1 ∧
    volume.real X / volume.real E < volume.real Y / volume.real E ∧
    volume.real Y / volume.real E < volume.real A / volume.real E := by
  have pe := n.inner.trans (n.middle.trans n.outer)
  have y := m.inner.trans (n.middle.trans n.outer)
  exact ⟨⟨div_pos m.positive pe,(div_le_one pe).mpr (m.middle.trans y).le⟩,
    ⟨div_pos (m.positive.trans m.middle) pe,(div_le_one pe).mpr y.le⟩,
    div_lt_div_of_pos_right m.middle pe,div_lt_div_of_pos_right m.inner pe⟩

/-- Join six sweeps. The half-volume test remains inside the same buffered
region even when one of the marked volumes exceeds half the core. -/
theorem nested_anchors (x : Regular X) (y : Regular Y) (a : Regular A) (o : Regular O)
    (e : Regular E) (b : Regular B) (xy : X ⊆ Y) (yb : Y ⊆ B) (ba : B ⊆ A)
    (ao : A ⊆ O) (oe : O ⊆ E) (px : 0 < volume.real X)
    (mx : volume.real X < volume.real Y) (my : volume.real Y < volume.real A)
    (ma : volume.real A < volume.real O) (mo : volume.real O < volume.real E)
    (pb : volume.real A / 2 < volume.real B) :
    ∃ U, Nested A O E B U ∧ Anchors X Y A E U := by
  have left := (sweep_chain empty x (empty_subset _)).join (sweep_chain x y xy)
  have mid := (sweep_chain y b yb).join (sweep_chain b a ba)
  have right := (sweep_chain a o ao).join (sweep_chain o e oe)
  let P := fun S => ((Sweep ∅ X S ∨ Sweep X Y S) ∨ (Sweep Y B S ∨ Sweep B A S)) ∨
    (Sweep A O S ∨ Sweep O E S)
  have h : Chain ∅ E P := (left.join mid).join right
  have sub : ∀ Z ∈ ({∅,X,Y,A,O,E} : Set (Set Space)), P Z := by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h.left
    · exact Or.inl (Or.inl (Or.inl (sweep_chain empty x (empty_subset _)).right))
    · exact Or.inl (Or.inl left.right)
    · exact Or.inr right.left
    · exact Or.inr (Or.inl (sweep_chain a o ao).right)
    exact h.right
  have pc := (px.trans mx).trans my
  have pe := pc.trans (ma.trans mo)
  obtain ⟨U,u,mono,size,j⟩ := h.select pe sub (anchor_injective px mx my ma mo)
  refine ⟨U,⟨pc,ma,mo,fun r hr => (h.range _ (u r hr)).2.2,mono,size,?_,
    j A (by simp),j O (by simp),?_,?_⟩,px,mx,my,j X (by simp),j Y (by simp)⟩
  · simpa using j ∅ (by simp)
  · simpa [pe.ne'] using j E (by simp)
  intro r hr v
  apply h.ordered (u _ hr) (show P B from
    Or.inl (Or.inr (Or.inl (sweep_chain y b yb).right)))
  exact (size _ hr).trans_lt (v.trans_lt pb)

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
