/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEscape

/-! # Uniform continuity from control of adjacent mesh cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {j k : ℕ}

/-- Every rational pulse observation is in at least one closed mesh cell. -/
theorem in_cell (n : ℕ) (a : Stamp) :
    ∃ j < 10*(n+1), a ∈ Icc (tick n j) (tick n (j+1)) := by
  have v : instant a ∈ I := a.property
  rcases eq_or_lt_of_le v.1 with h|h
  · have l : tick n 0 = a := le_antisymm
      (instant_le.mp ((tick_start n).trans h).le)
      (instant_le.mp ((tick_start n).trans h).symm.le)
    have m : 0 < 10*(n+1) := by positivity
    exact ⟨0,m,l.le,l.symm.le.trans (tick_step m).1⟩
  let t := instant a * (n+1)
  have p := Nat.ceil_pos.mpr (show 0 < t by unfold t; positivity)
  have q : ⌈t⌉₊ ≤ 10*(n+1) := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right v.2 (by positivity)
  let j := ⌈t⌉₊ - 1
  have k : j + 1 = ⌈t⌉₊ := Nat.sub_add_cancel p
  have l : j < 10*(n+1) := k.le.trans q
  have e := (Nat.ceil_eq_iff p.ne').mp (show ⌈t⌉₊ = ⌈t⌉₊ from rfl)
  refine ⟨j,l,instant_le.mp ?_,instant_le.mp ?_⟩
  · rw [tick_time l.le]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr e.1.le
  rw [tick_time l,Nat.succ_eq_add_one,k]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr e.2

/-- Two close observations cannot have a whole intervening cell. -/
theorem cell_gap (x : j < 10*(n+1)) (y : k < 10*(n+1))
    (v : a ∈ Icc (tick n j) (tick n (j+1))) (w : b ∈ Icc (tick n k) (tick n (k+1)))
    (h : dist (instant a) (instant b) < 1 / (n+1:ℝ)) : k ≤ j+1 := by
  by_contra! e
  have v₁ := instant_le.mpr v.2
  have w₁ := instant_le.mpr w.1
  rw [tick_time x] at v₁
  rw [tick_time y.le] at w₁
  have r : ((j+1:ℕ) : ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast e
  have d := div_le_div_of_nonneg_right r (by positivity : 0 ≤ (n:ℝ)+1)
  rw [add_div] at d
  rw [dist_comm,Real.dist_eq] at h
  linarith only [v₁,w₁,d,(le_abs_self _).trans_lt h]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
