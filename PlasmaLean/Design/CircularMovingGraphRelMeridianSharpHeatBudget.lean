/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatBound

/-! # A geometric cost for the peak carrier measurement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


/-- Area of an enclosing cross-section of the test support. -/
def sheetArea (R : ℝ) := volume.real (closedBall (0:Cone.Tangent) (R+1))

theorem sheetArea_nonneg (R : ℝ) : 0 ≤ sheetArea R := measureReal_nonneg

/-- The coefficient H bounds the stock in a wider patch, per unit
half-width. The first summand in parentheses bounds the transported
initial data using the two inventories. The Gaussian and the remainder
allowances are independent of the collision coefficient and cutoff. -/
def thinCost (R H : ℝ) :=
  6 * (1 + exp (1/4) * (8*sheetArea R*cost + |H| * cost + 4))

theorem thinCost_pos (R H : ℝ) : 0 < thinCost R H := by
  have := cost_nonneg
  have := sheetArea_nonneg R
  unfold thinCost
  positivity

theorem thinCost_nonneg (R H : ℝ) : 0 ≤ thinCost R H := (thinCost_pos _ _).le

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
