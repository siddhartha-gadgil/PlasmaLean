/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchoredChain

/-! # Buffered regular markers with strictly increasing volume -/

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

/-- Regularity, a witnessed nonempty innermost cell, and two strict
interior inclusions are sufficient for constructing both new labels. -/
structure Markers (X Y A : Set Space) : Prop where
  reg₁ : Regular X
  reg₂ : Regular Y
  live : X.Nonempty
  nested : closure X ⊆ Y
  inside : closure Y ⊆ A

/-- A nonempty regular cell with closure inside another leaves an open
piece between them, so their Lebesgue volumes are distinct. -/
theorem Regular.growth (x : Regular X) (y : Regular Y) (ne : X.Nonempty)
    (sub : closure X ⊆ Y) : 0 < volume.real X ∧ volume.real X < volume.real Y := by
  have c := y.bd.isCompact_closure
  obtain ⟨g,h⟩ := matching_geometry x.op y.op c sub ne
    (fun a => c.ne_univ (by rw [a,closure_univ]))
  have p := g.pos
  have u := g.inner
  have w := g.outer
  rw [h.total] at p
  rw [h.fraction] at u w
  exact ⟨by simpa using (lt_div_iff₀ p).mp u,(div_lt_one p).mp w⟩

/-- The inner volume is positive and neither additional radius collides
with another prescribed radius. -/
theorem Markers.growth (m : Markers X Y A) (a : Regular A) :
    0 < volume.real X ∧ volume.real X < volume.real Y ∧ volume.real Y < volume.real A := by
  obtain ⟨p,l⟩ := m.reg₁.growth m.reg₂ m.live m.nested
  exact ⟨p,l,(m.reg₂.growth a (m.live.mono (subset_closure.trans m.nested)) m.inside).2⟩

/-- Enlarge the half-volume buffer around the closure of the two marked
cells. Even the auxiliary buffer is strictly separated from both neighbours. -/
theorem Markers.buffer (m : Markers X Y A) (a : Regular A) (pa : 0 < volume.real A) :
    ∃ B, Regular B ∧ closure B ⊆ A ∧ volume.real A/2 < volume.real B ∧
      closure Y ⊆ B ∧ volume.real Y < volume.real B ∧ volume.real B < volume.real A := by
  obtain ⟨S,s,b,p⟩ := half_buffer a pa
  obtain ⟨B,d,e,j⟩ := buffered (s.bd.isCompact_closure.union m.reg₂.bd.isCompact_closure)
    a.op (union_subset b m.inside)
  have sb : S ⊆ B := subset_closure.trans (subset_union_left.trans e)
  have yb : closure Y ⊆ B := subset_union_right.trans e
  have ne := m.live.mono (subset_closure.trans m.nested)
  exact ⟨B,d,j,p.trans_le (measureReal_mono sb d.bd.measure_lt_top.ne),yb,
    (m.reg₂.growth d ne yb).2,(d.growth a (ne.mono (subset_closure.trans yb)) j).2⟩

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
