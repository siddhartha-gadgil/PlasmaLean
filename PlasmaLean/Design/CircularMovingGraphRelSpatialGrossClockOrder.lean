/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeRecord

/-! # Causal order on space with an active clock -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- The clock is allowed to stop. Motion while the clock is stopped
is forbidden. This will encode reservoirs before birth and after death. -/
def Before (x y : ℝ × Space) := dist x.2 y.2 ≤ SI.light * (y.1-x.1)

theorem refl (x : ℝ × Space) : Before x x := by simp [Before]

theorem Before.time (h : Before x y) : x.1 ≤ y.1 := by
  have e : 0 ≤ SI.light * (y.1-x.1) := dist_nonneg.trans h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e light_pos)

def defect (x y : ℝ × Space) := max 0 (dist x.2 y.2 - SI.light * (y.1-x.1))

theorem defect_nonneg (x y) : 0 ≤ defect x y := le_max_left _ _

theorem defect_zero : defect x y = 0 ↔ Before x y := by
  rw [defect,max_eq_left_iff,sub_nonpos]
  rfl

theorem defect_triangle (x y z) : defect x z ≤ defect x y + defect y z := by
  apply max_le (add_nonneg (defect_nonneg _ _) (defect_nonneg _ _))
  have a : dist x.2 y.2 - SI.light * (y.1-x.1) ≤ defect x y := le_max_right _ _
  have b : dist y.2 z.2 - SI.light * (z.1-y.1) ≤ defect y z := le_max_right _ _
  linarith only [dist_triangle x.2 y.2 z.2,a,b]

theorem Before.trans (h : Before x y) (g : Before y z) : Before x z :=
  defect_zero.mp (le_antisymm ((defect_triangle _ y _).trans_eq (by
    rw [defect_zero.mpr h,defect_zero.mpr g,add_zero])) (defect_nonneg _ _))

theorem defect_bound (x y) : defect x y ≤ (1+SI.light)*dist x y := by
  apply max_le (mul_nonneg (add_nonneg zero_le_one light_pos.le) dist_nonneg)
  have m : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have l : x.1-y.1 ≤ dist x y := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact (le_abs_self _).trans (le_max_left _ _)
  linarith only [m,mul_le_mul_of_nonneg_left l light_pos.le]

/-- A space-time probe. The ambient space permits spacetime mollification of increasing functions. -/
abbrev Test := C(ℝ × Space,ℝ)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
