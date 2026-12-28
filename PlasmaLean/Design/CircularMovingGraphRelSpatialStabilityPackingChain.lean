/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNuclei

/-! # An a priori nested sweep from one observation ball to the resolved anchor -/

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
namespace Centers


variable {D E : Set Space} {F : Finset Space} {r : ℝ}


variable {S : Set Space} {b : Space}

/-- At an intervening step we have filled a positive number of
whole unit balls and added at most one more. Nothing is chosen from
the measured gaps or the eventual kinetic data. -/
def Stage (F : Finset Space) (r : ℝ) (b : Space) (S : Set Space) :=
  S ⊆ ball b r ∨ ∃ G : Finset Space, G ⊆ F ∧ G.Nonempty ∧
    ∃ z ∈ F, blocks G r ⊆ S ∧ S ⊆ blocks G r ∪ ball z r

theorem Stage.enlarge {G : Finset Space} (a : Stage F r b S) (i : F ⊆ G) :
    Stage G r b S := by
  rcases a with a|⟨K,k,p,z,h,j⟩
  · exact Or.inl a
  exact Or.inr ⟨K,k.trans i,p,z,i h,j⟩

theorem stages (p : 0 < r) (i : F.Nonempty) :
    ∃ b ∈ F, ∃ P, Chain ∅ (blocks F r) P ∧ ∀ S, P S → Stage F r b S := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at i
  | insert z G h ih =>
    have a := regular_blocks (insert z G) p.le
    have e : blocks (insert z G) r = blocks G r ∪ ball z r := by
      simp [blocks,union_comm]
    have g : G ⊆ insert z G := Finset.subset_insert _ _
    have hz := Finset.mem_insert_self z G
    rcases G.eq_empty_or_nonempty with rfl|j
    · have t := sweep_chain Cuts.empty a (empty_subset _)
      refine ⟨z,hz,_,t,fun S hs => Or.inl ?_⟩
      simpa [blocks] using (t.range S hs).2.1
    obtain ⟨b,hb,P,k,w⟩ := ih j
    have l := sweep_chain (regular_blocks G p.le) a (by rw [e]; exact subset_union_left)
    refine ⟨b,g hb,_,k.join l,?_⟩
    rintro S (h|h)
    · exact (w S h).enlarge g
    obtain ⟨s,y,_⟩ := l.range _ h
    exact Or.inr ⟨G,g,j,z,hz,s,e ▸ y⟩

/-- The last sweep fills the thin uncovered shell. -/
structure Layout (D : Set Space) (r : ℝ) (b : Space) (P : Set Space → Prop) : Prop where
  chain : Chain ∅ D P
  center : b ∈ D
  covered : ∀ S, P S →
    (volume.real D ≤ 2*volume.real S) ∨
    ∃ F : Finset Space, Packing F D r ∧ Stage F r b S

theorem layout (m : Regular D) (p : 0 < r) (k : 0 < volume.real D)
    (small : volume.real E ≤ volume.real D / 2) (fe : volume E ≠ ⊤)
    (ok : ∀ b ∈ D \ E, ball b r ⊆ D) :
    ∃ b P, Layout D r b P := by
  obtain ⟨F,a,y⟩ := pack m.bd.measure_lt_top.ne p ok
  have d : D ⊆ blocks F r ∪ E := by
    intro z hz
    by_cases i : z ∈ E
    · exact Or.inr i
    exact Or.inl (y ⟨hz,i⟩)
  have h := regular_blocks F p.le
  have w := (measureReal_mono d (measure_union_ne_top h.bd.measure_lt_top.ne fe)).trans
    (measureReal_union_le _ _)
  have j : F.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at w
    simp [blocks] at w
    linarith only [k,w,small]
  obtain ⟨b,hb,P,l,s⟩ := stages p j
  have t := sweep_chain h m a.inside
  refine ⟨b,_,l.join t,a.inside (mem_iUnion₂.mpr ⟨b,hb,mem_ball_self p⟩),?_⟩
  rintro S (v|v)
  · exact Or.inr ⟨F,a,s S v⟩
  obtain ⟨u,_,g⟩ := t.range _ v
  left
  linarith only [measureReal_mono u g.bd.measure_lt_top.ne (μ:=volume),w,small]

end Centers

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
