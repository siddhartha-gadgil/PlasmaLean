/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragClock

/-! # Exact rational enclosures for the drag thresholds -/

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

theorem cube_bounds {x a b : ℝ} (p : 0 < x) (l : 0 ≤ a) (h : 0 ≤ b)
    (u : a^2 < x^3) (v : x^3 < b^2) : speedCube x ∈ Ioo a b := by
  have e : speedCube x ^ 2 = x ^ 3 := by
    rw [speedCube,mul_pow,Real.sq_sqrt p.le]
    ring
  exact ⟨(sq_lt_sq₀ l (positive p).le).mp (u.trans_eq e.symm),
    (sq_lt_sq₀ (positive p).le h).mp (e.trans_lt v)⟩

theorem cube_300 : speedCube 300 ∈ Ioo 5196 5197 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_350 : speedCube 350 ∈ Ioo 6547 6548 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_500 : speedCube 500 ∈ Ioo 11180 11181 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_550 : speedCube 550 ∈ Ioo 12898 12899 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_700 : speedCube 700 ∈ Ioo 18520 18521 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_1300 : speedCube 1300 ∈ Ioo 46872 46873 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_1500 : speedCube 1500 ∈ Ioo 58094 58095 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cube_6100 : speedCube 6100 ∈ Ioo 476425 476426 :=
  cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
