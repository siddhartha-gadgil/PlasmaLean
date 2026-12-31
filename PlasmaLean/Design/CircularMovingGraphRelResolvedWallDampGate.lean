/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDampWeight

/-! # Absorbing a positive birth source with a single weight -/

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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {V : ℝ × Space → ℝ} {b : ℝ}

theorem timed_gate (d : Regular D) (c : Continuous V) (n : ∀ z, 0 ≤ V z)
    (k : 0 ≤ K) (a : WallBirth.Inheritance y K) (i : Fin 4) :
    (∫ z, V (z.1, z.2.1) ∂incoming D y i 0 10) ≤
      (∫ z, V (z.1, z.2.1) ∂sample D y i 0) +
        K * ∫ z, V (z.1, z.2.1) ∂occupied D y 2 0 10 := by
  have := incoming_finite d y i 0 10
  have := occupied_finite d y 2 0 10
  have g : Continuous (fun z : State => V (z.1, z.2.1)) := c.comp (by fun_prop)
  have l := compact_int (compact d y i 0 10)
    (incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)) g
  rw [incoming] at l ⊢
  obtain ⟨r,s⟩ := integrable_add_measure.mp l
  rw [integral_add_measure r s]
  have j := compact_int (compact d y 2 0 10) (occupied_inside d y 2 0 10) g
  exact add_le_add le_rfl (a.integral d k i 0 10 c.measurable n j)

/-- No time-independent balance identity is needed. A strict drift
margin pays even for electrons that can produce further electrons. -/
theorem Discount.transfer (e : Discount D y 2 E V b) (p : Discount D y i P V b)
    (d : Regular D) (c : Continuous V) (n : ∀ z, 0 ≤ V z) (k : 0 ≤ K)
    (a : WallBirth.Inheritance y K) (f : 6 * K ≤ b)
    (w : ∀ z ∈ chamber D y i 0 10, z.2.1 ∈ U → 1 ≤ V (z.1, z.2.1)) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤
      3 * ((∫ z, V (z.1, z.2.1) ∂sample D y i 0) +
        ∫ z, V (z.1, z.2.1) ∂sample D y 2 0) := by
  have h := (mul_le_mul_of_nonneg_right f
    (show 0 ≤ ∫ z, V (z.1, z.2.1) ∂occupied D y 2 0 10 from
      integral_nonneg fun _ => n _)).trans e.stock
  have u := timed_gate d c n k a i
  have v := timed_gate d c n k a 2
  linarith only [p.visits U w, h, u, v]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
