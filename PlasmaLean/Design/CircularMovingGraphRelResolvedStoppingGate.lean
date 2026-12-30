/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingIntegrated

/-! # All birth costs bounded by electron occupation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

theorem gate (d : Regular D) (a : Continuous ψ) (c : Continuous χ)
    (n : ∀ x, 0 ≤ χ x) (o : ∀ x, χ x ≤ ψ x) (k : 0 ≤ K)
    (b : WallBirth.Inheritance y K) (i : Fin 4) :
    (∫ z, χ z.2.1 ∂incoming D y i 0 10) ≤
      (∫ z, χ z.2.1 ∂sample D y i 0) + K * ∫ z, ψ z.2.1 ∂occupied D y 2 0 10 := by
  have := incoming_finite d y i 0 10
  have := occupied_finite d y 2 0 10
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have h : Continuous (fun z : State => ψ z.2.1) := a.comp (continuous_fst.comp continuous_snd)
  have l := compact_int (compact d y i 0 10)
    (incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)) g
  rw [incoming] at l ⊢
  obtain ⟨r,s⟩ := integrable_add_measure.mp l
  rw [integral_add_measure r s]
  have j := compact_int (compact d y 2 0 10) (occupied_inside d y 2 0 10) g
  have m := compact_int (compact d y 2 0 10) (occupied_inside d y 2 0 10) h
  apply add_le_add_right
  apply le_trans (b.integral d k i 0 10 (G := fun z => χ z.2)
    (c.measurable.comp measurable_snd) (fun z => n z.2) j)
  exact mul_le_mul_of_nonneg_left (integral_mono j m (fun z => o _)) k

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
