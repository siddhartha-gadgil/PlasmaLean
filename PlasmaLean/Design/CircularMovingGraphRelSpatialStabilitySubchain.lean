/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityNestedStep

/-! # A single regular nested family down to zero volume -/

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


variable {D Z W X : Set Space} {M α β ε : ℝ} {K : Finset Reading}


variable {U : ℕ → Set Space}

def Between (U : ℕ → Set Space) (S : Set Space) :=
  S = ∅ ∨ ∃ n, Cuts.Sweep (U (n+1)) (U n) S

theorem Sequence.sub (s : Sequence D W K α β U) (n : ℕ) : U n ⊆ D :=
  (s.order (Nat.zero_le n)).trans s.start.subset

theorem Sequence.interval (s : Sequence D W K α β U) (b : β ∈ Ioo (0:ℝ) 1)
    {z : ℝ} (a : z ∈ Ioc (0:ℝ) (volume.real D)) :
    ∃ n, z ∈ Icc (volume.real (U (n+1))) (volume.real (U n)) := by
  classical
  have p : 0 < volume.real D := s.start ▸ (s.anchor 0).pos
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (div_pos a.1 p) b.2
  have f (n : ℕ) : volume.real (U n) ≤ β^n * volume.real D := by
    induction n with
    | zero => simp [s.start]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (s.upper n).trans (mul_le_mul_of_nonneg_left ih b.1.le)
  have g : ∃ n, volume.real (U (n+1)) ≤ z :=
    ⟨n,(measureReal_mono (s.order (Nat.le_succ n)) (s.anchor n).reg.bd.measure_lt_top.ne).trans
      ((f n).trans ((lt_div_iff₀ p).mp h).le)⟩
  refine ⟨Nat.find g,Nat.find_spec g,?_⟩
  cases h : Nat.find g with
  | zero => rw [s.start]; exact a.2
  | succ m => exact (not_le.mp (Nat.find_min g (show m < Nat.find g by omega))).le

theorem Sequence.chain (s : Sequence D W K α β U) (b : β ∈ Ioo (0:ℝ) 1) :
    Chain ∅ D (Between U) := by
  have a (n) := sweep_chain (s.anchor (n+1)).reg (s.anchor n).reg (s.order (Nat.le_succ n))
  refine ⟨Or.inl rfl,Or.inr ⟨0,s.start ▸ (a 0).right⟩,?_,?_,?_⟩
  · rintro S (rfl|⟨n,h⟩)
    · exact ⟨Subset.rfl,empty_subset _,Cuts.empty⟩
    have w := (a n).range _ h
    exact ⟨empty_subset _,w.2.1.trans (s.sub n),w.2.2⟩
  · rintro S T (rfl|⟨n,h⟩) (rfl|⟨m,k⟩)
    · exact Or.inl Subset.rfl
    · exact Or.inl (empty_subset _)
    · exact Or.inr (empty_subset _)
    rcases lt_trichotomy n m with l|rfl|l
    · exact Or.inr (((a m).range _ k).2.1.trans ((s.order l).trans h.base))
    · exact h.chain k
    exact Or.inl (((a n).range _ h).2.1.trans ((s.order l).trans k.base))
  intro z hz
  have j : 0 ≤ z := by simpa using hz.1
  rcases j.eq_or_lt with rfl|p
  · exact ⟨∅,Or.inl rfl,by simp⟩
  obtain ⟨n,e⟩ := s.interval b ⟨p,hz.2⟩
  obtain ⟨X,hx,w⟩ := (a n).onto _ e
  exact ⟨X,Or.inr ⟨n,hx⟩,w⟩

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
