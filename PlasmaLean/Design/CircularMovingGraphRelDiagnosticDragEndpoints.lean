/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragExponential

/-! # Uniform clock estimates at the extremal critical energies -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {c x y z h : ℝ}

theorem cross_lt (a : 0 < c) (p : 0 < x) (q : 0 < y) (e : z < Real.exp (h*3))
    (r : speedCube x + speedCube c < z * (speedCube y + speedCube c)) :
    cross c x y < h := by
  have f := add_pos (positive q) (positive a)
  exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    ((Real.log_lt_iff_lt_exp (div_pos (add_pos (positive p) (positive a)) f)).mpr
      (((div_lt_iff₀ f).mpr r).trans e))

theorem lt_cross (a : 0 < c) (p : 0 < x) (q : 0 < y) (e : Real.exp (h*3) < z)
    (r : z * (speedCube y + speedCube c) < speedCube x + speedCube c) :
    h < cross c x y := by
  have f := add_pos (positive q) (positive a)
  exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    ((Real.lt_log_iff_exp_lt (div_pos (add_pos (positive p) (positive a)) f)).mpr
      (e.trans ((lt_div_iff₀ f).mpr r)))

theorem high_critical :
    0.244 < cross 700 1300 550 ∧ cross 700 6100 1300 < 0.675 := by
  constructor
  · apply lt_cross (z:=2.08) (by norm_num) (by norm_num) (by norm_num)
    · rw [show (0.244:ℝ)*3 = 0.732 by norm_num]
      exact first_upper
    linarith only [cube_1300.1,cube_550.2,cube_700.2]
  apply cross_lt (z:=7.57) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (0.675:ℝ)*3 = 2.025 by norm_num]
    exact first_lower
  linarith only [cube_6100.2,cube_1300.1,cube_700.1]

theorem low_critical : cross 300 6100 550 < 1.10 := by
  apply cross_lt (z:=27) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (1.10:ℝ)*3 = 3.3 by norm_num]
    exact second_lower
  linarith only [cube_6100.2,cube_550.1,cube_300.1]

theorem middle_critical :
    0.454 < cross 500 1500 350 ∧ cross 500 6100 350 < 1.105 := by
  constructor
  · apply lt_cross (z:=3.906) (by norm_num) (by norm_num) (by norm_num)
    · rw [show (0.454:ℝ)*3 = 1.362 by norm_num]
      exact second_upper
    linarith only [cube_1500.1,cube_350.2,cube_500.2]
  apply cross_lt (z:=27.51) (by norm_num) (by norm_num) (by norm_num)
  · rw [show (1.105:ℝ)*3 = 3.315 by norm_num]
    exact third_lower
  linarith only [cube_6100.2,cube_350.1,cube_500.1]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
