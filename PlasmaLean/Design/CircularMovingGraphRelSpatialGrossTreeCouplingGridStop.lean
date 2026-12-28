/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFourth

/-! # A deterministic stopping barrier for finite sets of phase observations -/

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

namespace LaterMoment

/-- No monitored observation has yet reached the barrier. -/
def safe (f : State → State → ℝ) (γ : ℝ) (a : Stamp) (F : Finset Stamp) : Set Book :=
  {z | ∀ c ∈ F, f (z a) (z c) < γ}

/-- Monitoring at finitely many times gives an event known at their
common upper time. -/
theorem safe_known (m : Measurable (Function.uncurry f)) (j : a ≤ b)
    (l : ∀ c ∈ F, c ≤ b) : MeasurableSet[observed b] (safe f γ a F) := by
  let : MeasurableSpace Book := observed b
  have e (c : Stamp) (u : c ≤ b) : Measurable (fun z : Book => z c) :=
    (current_known c).mono (observed.mono u) le_rfl
  have h (c : Stamp) (u : c ∈ F) : MeasurableSet {z : Book | f (z a) (z c) < γ} :=
    measurableSet_lt (m.comp ((e a j).prodMk (e c (l c u)))) measurable_const
  have k : safe f γ a F = ⋂ c ∈ F, {z : Book | f (z a) (z c) < γ} := by
    ext
    simp [safe]
  rw [k]
  exact MeasurableSet.iInter (fun c => MeasurableSet.iInter (h c))

open Classical in
/-- The variation retained at the last endpoint if safe. Once an
observation breaches the threshold the payout is its threshold value. -/
def stopped (f : State → State → ℝ) (γ : ℝ) (a b : Stamp) (F : Finset Stamp) (z : Book) :=
  if z ∈ safe f γ a F then f (z a) (z b) else γ

/-- Adding a possible hit at c charges at most the earlier value plus the
increment on the newly confirmed safe event. -/
theorem stopped_step (f : State → State → ℝ) (γ : ℝ) (a b c : Stamp)
    (F : Finset Stamp) (z : Book) :
    stopped f γ a b (insert c F) z ≤ stopped f γ a c F z +
      (safe f γ a (insert c F)).indicator (fun z => f (z a) (z b) - f (z a) (z c)) z := by
  by_cases e : z ∈ safe f γ a (insert c F)
  · have v : z ∈ safe f γ a F := fun d k => e d (Finset.mem_insert_of_mem k)
    rw [indicator_of_mem e]
    simp [stopped,e,v]
  rw [indicator_of_notMem e,add_zero]
  by_cases k : z ∈ safe f γ a F
  · have j : γ ≤ f (z a) (z c) := by
      by_contra! r
      exact e (fun d m => (Finset.mem_insert.mp m).elim (fun u => u.symm ▸ r) (k d))
    simpa [stopped,e,k] using j
  simp [stopped,e,k]

end LaterMoment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
