/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDynamics

/-! # Continuity and phase constraints across every restart -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

theorem Coherent.paste (c : Coherent h₀) (R : ℝ → ℝ → Prop)
    (j : ∀ n < Join.length h₀, R (knot h₀ n) (knot h₀ (n+1)))
    (b : ∀ x y z, x ≤ y → y ≤ z → R x y → R y z → R x z) :
    R (birth h₀) (finish h₀) := by
  have l (n : ℕ) (i : n < Join.length h₀) : R (knot h₀ 0) (knot h₀ (n+1)) := by
    induction n with
    | zero => exact j _ i
    | succ n ih =>
      exact b _ _ _ (c.mono (Nat.zero_le _) i.le) (c.inc i).le
        (ih (Nat.lt_of_succ_lt i)) (j _ i)
  have a := l _ (Nat.sub_lt c.nonempty Nat.one_pos)
  rw [Nat.sub_add_cancel c.nonempty,← c.end_time] at a
  exact a

theorem Coherent.window (c : Coherent h₀) (j : n < Join.length h₀) :
    Icc (knot h₀ n) (knot h₀ (n+1)) ⊆ I := by
  rw [← c.left j,← c.right j]
  exact Icc_subset_Icc (c.stamps n j).1.1.le (c.stamps n j).2.2.1

theorem Dynamics.continuous (d : Dynamics D y i h₀) :
    ContinuousOn (phase h₀) (Icc (birth h₀) (finish h₀)) := by
  refine d.paste (fun x y => ContinuousOn (phase h₀) (Icc x y)) ?_ ?_
  · intro n j
    exact ((d.visits n j).continuous.mono (d.window j)).congr fun _ t => d.read j t
  intro x y z i j b c
  rw [← Icc_union_Icc_eq_Icc i j]
  exact b.union_of_isClosed c isClosed_Icc isClosed_Icc

theorem Dynamics.support (d : Dynamics D y i h₀) :
    ∀ t ∈ Icc (birth h₀) (finish h₀), phase h₀ t ∈ chamber D y i 0 10 ∧
      (phase h₀ t).1 = t := by
  refine d.paste (fun x z => ∀ t ∈ Icc x z, phase h₀ t ∈ chamber D y i 0 10 ∧
    (phase h₀ t).1 = t) ?_ ?_
  · intro n j t l
    have k := d.window j l
    rw [d.read j l]
    exact ⟨(d.visits n j).inside _ k,
      (d.visits n j).stamp _ ⟨(d.left j).trans_le l.1,k.2⟩⟩
  intro x y z i j b c t h
  rw [← Icc_union_Icc_eq_Icc i j] at h
  exact h.elim (b t) (c t)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
