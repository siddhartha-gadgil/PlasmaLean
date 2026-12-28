/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord

/-! # A bounded test for the compensated dynamics under first moments alone -/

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


/-- A bounded test vanishing only at zero. It allows pathwise rigidity
without a second moment of the integrated force. -/
def penalty (x : ℝ) : ℝ := x^2 / (1+x^2)

/-- Exact divided difference, including the diagonal. -/
def slope (x y : ℝ) : ℝ := (x+y) / ((1+x^2)*(1+y^2))

theorem penalty_cont : Continuous penalty :=
  (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    (fun x => by dsimp; positivity)

theorem slope_cont : Continuous (fun x : ℝ × ℝ => slope x.1 x.2) := by
  unfold slope
  fun_prop (disch := intros; positivity)

theorem penalty_zero (x : ℝ) : penalty x = 0 ↔ x = 0 := by
  simp [penalty,div_eq_zero_iff,show (1+x^2) ≠ 0 by positivity]

theorem penalty_nonneg (x : ℝ) : 0 ≤ penalty x := by unfold penalty; positivity

theorem penalty_le (x : ℝ) : ‖penalty x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (penalty_nonneg x)]
  exact (div_le_iff₀ (by positivity : 0 < 1+x^2)).mpr (by linarith)

theorem slope_le (x y : ℝ) : ‖slope x y‖ ≤ 1 := by
  rw [slope,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2))]
  apply (div_le_iff₀ (by positivity)).mpr
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (y+1),sq_nonneg (x-1),
    sq_nonneg (y-1),sq_nonneg (x*y)]

theorem slope_sub (x y : ℝ) : penalty y - penalty x = slope x y * (y-x) := by
  unfold slope penalty
  field_simp
  ring

theorem penalty_upper (x d : ℝ) :
    penalty (x+d) - penalty x ≤ slope x x * d + d^2 := by
  have h : penalty (x+d) - penalty x =
      slope x x * d + d^2 / (1+x^2)^2 -
      ((x+d)^2-x^2)^2 / ((1+x^2)^2 * (1+(x+d)^2)) := by
    unfold penalty slope
    field_simp
    ring
  rw [h]
  apply (sub_le_self _ (by positivity)).trans
  exact add_le_add le_rfl (div_le_self (by positivity)
    (one_le_pow₀ (show 1 ≤ 1+x^2 by nlinarith)))

/-- The quadratic error involves only the uncompensated increment.
The force increment is multiplied by a bounded term continuous at zero. -/
theorem penalty_step {x y d e : ℝ} (h : y = x+d-e) :
    penalty y - penalty x ≤ slope x x * (y-x) + d^2 +
      ‖slope x x - slope (x+d) y‖ * ‖e‖ := by
  have l := slope_sub (x+d) y
  rw [show y-(x+d) = -e by linarith] at l
  have k : (slope x x - slope (x+d) y) * e ≤ ‖slope x x - slope (x+d) y‖ * ‖e‖ := by
    rw [← norm_mul,Real.norm_eq_abs]
    exact le_abs_self _
  rw [show y-x = d-e by linarith]
  linarith only [penalty_upper x d,l,k]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
