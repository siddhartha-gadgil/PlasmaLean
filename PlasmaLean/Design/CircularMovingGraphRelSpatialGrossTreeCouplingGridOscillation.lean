/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFourthLimit

/-! # Monitoring every rational observation across all mesh subintervals -/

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
variable {f g h k : State → State → ℝ}
variable {V : Set Book} {d : Stamp}
variable {γ : ℝ} {q : Marked → ℝ}

/-- An increment from a mesh point reaches the specified threshold
somewhere on the corresponding interval, with either endpoint included. -/
def excursion (f : State → State → ℝ) (γ : ℝ) (n k : ℕ) :=
  ⋃ j ∈ Finset.range k, reached f γ (tick n j) (tick n (j+1))

/-- Interval-wise probability bounds add on the single occupation law.
The monitored events may overlap. -/
theorem excursion_bound [IsFiniteMeasure P] (v : 0 ≤ γ) (m : Integrable q Q)
    (l : ∀ᵐ z ∂Q, z ∈ during 0 10)
    (h : ∀ j < 10*(n+1), P.real (reached f γ (tick n j) (tick n (j+1))) * γ ≤
      ∫ z in during (instant (tick n j)) (instant (tick n (j+1))), q z ∂Q) :
    P.real (excursion f γ n (10*(n+1))) * γ ≤ ∫ z, q z ∂Q := by
  have r (j : ℕ) (u : j ≤ 10*(n+1)) :
      P.real (excursion f γ n j) * γ ≤ ∫ z in during 0 (instant (tick n j)), q z ∂Q := by
    induction j with
    | zero => simp [excursion,during]
    | succ j ih =>
      have a : 0 ≤ instant (tick n j) := (tick n j).property.1
      have b := instant_le.mpr (tick_step (j:=j) u).1
      have d : excursion f γ n (j+1) =
          reached f γ (tick n j) (tick n (j+1)) ∪ excursion f γ n j := by
        simp [excursion,Finset.range_add_one]
      rw [d,during_add m a b,add_comm (∫ z in during 0 (instant (tick n j)), q z ∂Q)]
      apply (mul_le_mul_of_nonneg_right (measureReal_union_le _ _) v).trans
      rw [add_mul]
      exact add_le_add (h j u) (ih (Nat.le_of_succ_le u))
  have k := r _ le_rfl
  rwa [tick_end,Measure.restrict_eq_self_of_ae_mem l] at k

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
