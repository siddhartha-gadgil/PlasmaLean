/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalPulse

/-! # Selecting volume labels through prescribed members of a chain -/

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

/-- Retain all distinguished members exactly. Different nondistinguished
members may have equal volume. -/
theorem Chain.select {P : Set Space → Prop} (h : Chain ∅ E P)
    (pe : 0 < volume.real E) {S : Set (Set Space)} (sub : ∀ X ∈ S, P X)
    (inj : InjOn volume.real S) :
    ∃ U : ℝ → Set Space, (∀ r ∈ Icc (0:ℝ) 1, P (U r)) ∧ MonotoneOn U (Icc 0 1) ∧
      (∀ r ∈ Icc (0:ℝ) 1, volume.real (U r) = r * volume.real E) ∧
      ∀ X ∈ S, U (volume.real X / volume.real E) = X := by
  have pick (r : ℝ) : ∃ Z, r ∈ Icc (0:ℝ) 1 →
      P Z ∧ volume.real Z = r * volume.real E ∧
      ∀ X ∈ S, volume.real X = r * volume.real E → Z = X := by
    by_cases hit : ∃ X ∈ S, volume.real X = r * volume.real E
    · obtain ⟨Z,hz,v⟩ := hit
      exact ⟨Z,fun _ => ⟨sub _ hz,v,fun _ hx w => inj hz hx (v.trans w.symm)⟩⟩
    by_cases hr : r ∈ Icc (0:ℝ) 1
    · obtain ⟨Z,z,w⟩ := h.onto (r * volume.real E)
        ⟨by simpa using mul_nonneg hr.1 pe.le,mul_le_of_le_one_left pe.le hr.2⟩
      exact ⟨Z,fun _ => ⟨z,w,fun X hx g => (hit ⟨X,hx,g⟩).elim⟩⟩
    exact ⟨∅,fun ht => (hr ht).elim⟩
  choose U u using pick
  refine ⟨U,fun r hr => (u r hr).1,?_,fun r hr => (u r hr).2.1,?_⟩
  · intro x hx y hy l
    rcases l.eq_or_lt with rfl | j
    · exact le_rfl
    apply h.ordered (u x hx).1 (u y hy).1
    rw [(u x hx).2.1,(u y hy).2.1]
    exact mul_lt_mul_of_pos_right j pe
  intro X hx
  have le := measureReal_mono (μ:=volume) (h.range _ (sub _ hx)).2.1
    (h.range _ h.right).2.2.bd.measure_lt_top.ne
  have a : 0 ≤ volume.real X / volume.real E := div_nonneg measureReal_nonneg pe.le
  exact (u _ ⟨a,(div_le_one pe).mpr le⟩).2.2 X hx (div_mul_cancel₀ _ pe.ne').symm

/-- Strict volume growth makes the labels injective on the six given sets. -/
theorem anchor_injective (px : 0 < volume.real X) (xy : volume.real X < volume.real Y)
    (ya : volume.real Y < volume.real A) (ao : volume.real A < volume.real O)
    (oe : volume.real O < volume.real E) :
    InjOn volume.real {∅,X,Y,A,O,E} := by
  intro s hs t ht e
  have z : volume.real (∅ : Set Space) = 0 := by simp
  simp only [mem_insert_iff,mem_singleton_iff] at hs ht
  grind

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
