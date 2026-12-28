/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionTest

/-! # Equality of all bounded spacetime readings of the two currents -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u : Y → ℝ × Space} {v : Y → Space}
    {p : Z → ℝ × Space} {q : Z → Space} {F : ℝ × Space → Space}

theorem test_agree (b : Measurable F)
    (m : Measurable u) (k : Measurable v) (i : Integrable v μ)
    (h : ∀ᵐ y ∂μ, ‖F (u y)‖ ≤ SI.light)
    (n : Measurable p) (l : Measurable q) (j : Integrable q ν)
    (r : ∀ᵐ z ∂ν, ‖F (p z)‖ ≤ SI.light)
    (eq : ∀ C : Set (ℝ × Space), MeasurableSet C →
      (∫ y in u ⁻¹' C, v y ∂μ) = ∫ z in p ⁻¹' C, q z ∂ν) :
    (∫ y, ⟪F (u y),v y⟫ ∂μ) = ∫ z, ⟪F (p z),q z⟫ ∂ν := by
  apply tendsto_nhds_unique (test_limit b m k i h)
  refine (test_limit b n l j r).congr' (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [simple_test m i (approximants b a),simple_test n j (approximants b a)]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (fun x => ⟪w,x⟫) (eq _ ((approximants b a).measurableSet_fiber w)).symm

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
