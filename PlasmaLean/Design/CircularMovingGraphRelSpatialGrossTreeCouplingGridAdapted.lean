/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEvent
public import Mathlib.Probability.Martingale.Basic

/-! # Adapted compensation by the actual conditional generator integrals -/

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

/-- Canonical filtration of the countable history. -/
abbrev observations : Filtration ℕ (MeasurableSpace.pi (X:=fun _ : ℕ => State)) :=
  Filtration.piLE (X:=fun _ => State)

/-- Cumulative conditional generator integrals up to the indicated time. -/
def accrued (L : ℕ → Kernel State State) (u : Transition.Jet State) :
    ℕ → (ℕ → State) → ℝ
  | 0 => fun _ => 0
  | n+1 => fun w => accrued L u n w + prediction L u.2.1 n w

/-- The kinetic reward corrected by its accumulated conditional drift. -/
def compensated (L : ℕ → Kernel State State) (u : Transition.Jet State)
    (n : ℕ) (w : ℕ → State) := u.1 (w n) - accrued L u n w

/-- The current coordinate is known at the current observation. -/
theorem known (n : ℕ) : Measurable[observations n] (fun w : ℕ → State => w n) := by
  have m : Measurable[observations n] (past n) := by
    rw [observations,Filtration.piLE_eq_comap_frestrictLe]
    exact Measurable.of_comap_le le_rfl
  exact (now_meas n).comp m

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- The cumulative drift is integrable at every finite observation. -/
theorem accrued_int (h : u ∈ tests y i) (n : ℕ) : Integrable (accrued L u n) H := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n e => exact e.add (p.drift_int h n)

/-- Each new compensation increment depends on the past through the
start of its slab, so the cumulative drift is adapted. -/
theorem accrued_adapted (h : u ∈ tests y i) : StronglyAdapted observations (accrued L u) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n e =>
    have v : StronglyMeasurable[observations n] (prediction L u.2.1 n) :=
      (((p.step n).tests_reg _ h).2.1.stronglyMeasurable.integral_kernel (κ:=L n)).comp_measurable
        (known n)
    exact (e.add v).mono (observations.mono (Nat.le_succ n))

/-- The compensated reward is adapted to the natural filtration. -/
theorem adapted (h : u ∈ tests y i) : StronglyAdapted observations (compensated L u) := by
  intro n
  exact ((((p.step n).tests_reg _ h).1.measurable.comp (known n)).stronglyMeasurable).sub
    (p.accrued_adapted h n)

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
