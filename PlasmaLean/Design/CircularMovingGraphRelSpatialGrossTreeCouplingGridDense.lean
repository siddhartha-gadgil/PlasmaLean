/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridBudget

/-! # Dense histories with a single additive conditional generator measure -/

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

/-- One pair of measures suffices for every rational observation time
in the pulse, every ordered pair of those times and every generator test. -/
theorem dense_ledger (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) : ∃ P Q, Ledger D y i univ P Q := by
  obtain ⟨A,B,X,Y,h⟩ := refining d p b
  exact ⟨X,Y,d,mem_univ _,mem_univ _,inferInstance,inferInstance,h.inside,
    fun a _ => h.marginal a,h.joint,fun _ _ _ _ => h.pairs,
    fun _ _ _ _ => h.budget,fun _ _ _ _ l _ => h.equation p l⟩

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Every observation on an active phase clock recovers the true
measured species distribution at that time. -/
theorem active (a : Stamp) :
    (P.map (fun w => w a)).restrict {z | z.1 = instant a} = sample D y i (instant a) := by
  rw [p.marginal a (mem_univ _),snapshot_active p.regular]

/-- The same history obeys all ordered causal constraints, almost surely. -/
theorem ordered : ∀ᵐ w ∂P, ∀ a b : Stamp, a ≤ b →
    feasible (instant a) (instant b) (w a) (w b) := by
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  by_cases h : a ≤ b
  · filter_upwards [p.pairs a (mem_univ _) b (mem_univ _) h] with w e
    exact fun _ => e
  exact ae_of_all _ fun _ e => (h e).elim

/-- The end observations determine the actual lifetime. All intermediate
clocks are clipped to this lifetime, simultaneously almost surely. -/
theorem lifetimes : ∀ᵐ w ∂P, ∀ a : Stamp,
    (w a).1 = max (w first).1 (min (instant a) (w last).1) := by
  filter_upwards [p.ordered] with w h
  exact fun a => clipped (h first a (first_le a)) (h a last (le_last a))

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
