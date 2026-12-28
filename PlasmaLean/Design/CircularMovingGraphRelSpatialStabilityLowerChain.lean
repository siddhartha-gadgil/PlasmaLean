/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDeficit

/-! # Replacing only the unresolved part of a nested survey -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {A B O E : Set Space} {U : ℝ → Set Space} {P : Set Space → Prop} {η : ℝ}

/-- Preserve the geometry and every resolved set. The anchored chain
has the given volume as its exact top set. -/
theorem replace_lower (n : Nested A O E B U) (a : η ∈ Ioc (0:ℝ) 1)
    (b : η ≤ n.geometry.θ) (i : U η ⊆ B) (c : Chain ∅ (U η) P) :
    ∃ V, Nested A O E B V ∧ (∀ z ≥ η, V z = U z) ∧ ∀ z ∈ Icc (0:ℝ) η, P (V z) := by
  classical
  have m := Ioc_subset_Icc_self a
  have pe : 0 < volume.real E := n.geometry.pos
  have pick (z : ℝ) : ∃ S,
      (η ≤ z → S = U z) ∧
      (z ∈ Icc (0:ℝ) η → P S ∧ volume.real S = z*volume.real E) ∧
      (z = 0 → S = ∅) := by
    by_cases h : z ∈ Icc (0:ℝ) η
    · by_cases d : z = 0
      · exact ⟨∅,fun e => (a.1.not_ge (d ▸ e)).elim,fun _ => ⟨c.left,by simp [d]⟩,fun _ => rfl⟩
      by_cases y : η ≤ z
      · have eq := le_antisymm y h.2
        exact ⟨U η,fun _ => congrArg U eq,fun _ => ⟨c.right,by rw [n.size _ m,eq]⟩,
          fun e => (d e).elim⟩
      obtain ⟨S,s,w⟩ := c.onto (z*volume.real E)
        ⟨by simpa using mul_nonneg h.1 pe.le,by rw [n.size _ m]; exact mul_le_mul_of_nonneg_right h.2 pe.le⟩
      exact ⟨S,fun g => (y g).elim,fun _ => ⟨s,w⟩,fun e => (d e).elim⟩
    exact ⟨U z,fun _ => rfl,fun e => (h e).elim,fun e => by rw [e,n.zero]⟩
  choose V hv using pick
  have first (z) (hz : z ∈ Icc (0:ℝ) η) := (hv z).2.1 hz
  have last (z) (hz : η ≤ z) := (hv z).1 hz
  refine ⟨V,⟨n.inner,n.middle,n.outer,?_,?_,?_,(hv 0).2.2 rfl,(last _ b).trans n.first,
    (last _ (b.trans n.occupied_mem.1.le)).trans n.second,(last 1 a.2).trans n.last,?_⟩,
    last,fun z hz => (first z hz).1⟩
  · intro z hz
    rcases le_total z η with l|l
    · exact (c.range _ (first _ ⟨hz.1,l⟩).1).2.2
    rw [last _ l]
    exact n.reg _ hz
  · intro x hx y hy xy
    rcases le_total η x with l|l
    · rw [last _ l,last _ (l.trans xy)]
      exact n.mono hx hy xy
    have u := first x ⟨hx.1,l⟩
    rcases le_total η y with k|k
    · rw [last _ k]
      exact (c.range _ u.1).2.1.trans (n.mono m hy k)
    have w := first y ⟨hy.1,k⟩
    rcases xy.eq_or_lt with rfl|j
    · exact le_rfl
    apply c.ordered u.1 w.1
    rw [u.2,w.2]
    exact mul_lt_mul_of_pos_right j pe
  · intro z hz
    rcases le_total z η with l|l
    · exact (first _ ⟨hz.1,l⟩).2
    rw [last _ l]
    exact n.size _ hz
  intro z hz x
  rcases le_total z η with l|l
  · exact (c.range _ (first _ ⟨hz.1,l⟩).1).2.1.trans i
  rw [last _ l]
  exact n.small _ hz x

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
