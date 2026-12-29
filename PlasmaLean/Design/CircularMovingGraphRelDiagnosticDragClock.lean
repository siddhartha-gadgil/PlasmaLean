/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticInstruments

/-! # Threshold crossing times for the continuous slowing comparison -/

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

/-- The common dimensional prefactor in the cube of the speed cancels
when the energies are expressed in keV. -/
def speedCube (x : ℝ) := x * Real.sqrt x

/-- Crossing time from x down to y as a fraction of the slowing time.
This comparison has a prescribed source and no escape. -/
def cross (c x y : ℝ) :=
  Real.log ((speedCube x + speedCube c) / (speedCube y + speedCube c)) / 3

variable {c x y z r : ℝ}

theorem positive (p : 0 < x) : 0 < speedCube x := mul_pos p (Real.sqrt_pos.mpr p)

theorem increasing (q : 0 < x) (p : x < y) : speedCube x < speedCube y :=
  mul_lt_mul_of_lt_of_le_of_nonneg_of_pos p (Real.sqrt_le_sqrt p.le)
    q.le (Real.sqrt_pos.mpr (q.trans p))

theorem cube_mono (q : 0 < x) (p : x ≤ y) : speedCube x ≤ speedCube y :=
  mul_le_mul p (Real.sqrt_le_sqrt p) (Real.sqrt_nonneg _) (q.le.trans p)

theorem cross_sub (a : 0 < c) (p : 0 < x) (q : 0 < y) :
    cross c x y =
      (Real.log (speedCube x + speedCube c) - Real.log (speedCube y + speedCube c))/3 := by
  rw [cross,Real.log_div (add_pos (positive p) (positive a)).ne'
    (add_pos (positive q) (positive a)).ne']

theorem cross_add (a : 0 < c) (p : 0 < x) (q : 0 < y) (h : 0 < z) :
    cross c x y + cross c y z = cross c x z := by
  rw [cross_sub a p q,cross_sub a q h,cross_sub a p h]
  ring

theorem cross_pos (a : 0 < c) (q : 0 < y) (h : y < x) : 0 < cross c x y :=
  div_pos (Real.log_pos ((one_lt_div (add_pos (positive q) (positive a))).mpr
    (add_lt_add_left (increasing q h) _))) (by norm_num)

theorem cross_mono (a : 0 < c) (q : 0 < y) (p : 0 < x) (h : x ≤ z) :
    cross c x y ≤ cross c z y := by
  rw [cross_sub a p q,cross_sub a (p.trans_le h) q]
  gcongr
  · exact add_pos (positive p) (positive a)
  exact cube_mono p h

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
