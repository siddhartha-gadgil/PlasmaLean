/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMargins

/-! # Choosing nested surveys with uniformly simple intermediate cuts -/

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

open Cuts GraphMetric.Dilation
variable {A O E B D S T U : Set Space} {L C K M t : ℝ}


/-- A sweep in each of four fixed ranges between the anchor volumes. -/
def Swept (A O E B S : Set Space) :=
  (Cuts.Sweep ∅ B S ∨ Cuts.Sweep B A S) ∨ Cuts.Sweep A O S ∨ Cuts.Sweep O E S

/-- Reselect the intermediate cuts on the same control volume. The
equal-volume case in the buffer condition is allowed. -/
theorem resweep {U : ℝ → Set Space} (n : Nested A O E B U)
    (b : Regular B) (ba : B ⊆ A) :
    ∃ V, Nested A O E B V ∧ ∀ r ∈ Icc (0:ℝ) 1, Swept A O E B (V r) := by
  have pe : 0 < volume.real E := n.geometry.pos
  have a := n.reg_A
  have o := n.reg_O
  have e := n.reg_E
  have ao : A ⊆ O := by
    have m := n.mono n.first_mem n.occupied_cut (by exact n.occupied_mem.1.le)
    change U (volume.real A / volume.real E) ⊆ U (volume.real O / volume.real E) at m
    rw [n.first,n.second] at m
    exact m
  have x := sweep_chain Cuts.empty b (empty_subset _)
  have y := sweep_chain b a ba
  have z := sweep_chain a o ao
  have chain : Chain ∅ E (Swept A O E B) :=
    (x.join y).join (z.join (sweep_chain o e n.sub_O))
  have half : volume.real A/2 ≤ volume.real B := by
    have k : n.geometry.θ/2 ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [n.geometry.inner,n.geometry.outer]
    have w : n.geometry.θ/2 * volume.real E = volume.real A/2 := by
      change volume.real A / volume.real E / 2 * volume.real E = _
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ pe.ne']
    rw [← w,← n.size _ k]
    exact measureReal_mono (n.small _ k w.le) b.bd.measure_lt_top.ne
  have get (r) (hr : r ∈ Icc (0:ℝ) 1) : ∃ S, Swept A O E B S ∧
      volume.real S = r * volume.real E ∧
      (r*volume.real E ≤ volume.real A/2 → S ⊆ B) := by
    by_cases p : r*volume.real E ≤ volume.real A/2
    · obtain ⟨S,h,w⟩ := x.onto _ ⟨by simpa using mul_nonneg hr.1 pe.le,p.trans half⟩
      exact ⟨S,Or.inl (Or.inl h),w,fun _ => (x.range _ h).2.1⟩
    obtain ⟨S,h,w⟩ := chain.onto _ ⟨by simpa using mul_nonneg hr.1 pe.le,
      mul_le_of_le_one_left pe.le hr.2⟩
    exact ⟨S,h,w,fun f => (p f).elim⟩
  have pick (r : ℝ) : ∃ S, r ∈ Icc (0:ℝ) 1 →
      Swept A O E B S ∧ volume.real S = r * volume.real E ∧
      (r*volume.real E ≤ volume.real A/2 → S ⊆ B) ∧
      (r = 0 ∨ r = volume.real A/volume.real E ∨ r = volume.real O/volume.real E ∨ r = 1 →
        S = U r) := by
    by_cases h : r ∈ Icc (0:ℝ) 1
    · by_cases w : r = 0 ∨ r = volume.real A/volume.real E ∨
          r = volume.real O/volume.real E ∨ r = 1
      · refine ⟨U r,fun _ => ⟨?_,n.size r h,n.small r h,fun _ => rfl⟩⟩
        rcases w with rfl|rfl|rfl|rfl
        · rw [n.zero]; exact chain.left
        · rw [n.first]; exact Or.inl (Or.inr y.right)
        · rw [n.second]; exact Or.inr (Or.inl z.right)
        rw [n.last]; exact chain.right
      obtain ⟨S,f,k,l⟩ := get _ h
      exact ⟨S,fun _ => ⟨f,k,l,fun m => (w m).elim⟩⟩
    exact ⟨∅,fun hr => (h hr).elim⟩
  choose V hv using pick
  have size (r) (hr : r ∈ Icc (0:ℝ) 1) := (hv r hr).2.1
  refine ⟨V,⟨n.inner,n.middle,n.outer,fun _ h => (chain.range _ (hv _ h).1).2.2,?_,size,
    ((hv 0 (by simp)).2.2.2 (Or.inl rfl)).trans n.zero,
    ((hv _ n.first_mem).2.2.2 (Or.inr (Or.inl rfl))).trans n.first,
    ((hv _ n.occupied_cut).2.2.2 (Or.inr (Or.inr (Or.inl rfl)))).trans n.second,
    ((hv 1 (by simp)).2.2.2 (Or.inr (Or.inr (Or.inr rfl)))).trans n.last,
    fun _ h => (hv _ h).2.2.1⟩,fun _ h => (hv _ h).1⟩
  intro i hi j hj h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  apply chain.ordered (hv i hi).1 (hv j hj).1
  rw [size i hi,size j hj]
  exact mul_lt_mul_of_pos_right lt pe

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
