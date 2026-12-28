/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentCost

/-! # A continuous penalty for infeasible causal displacements -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


def weight (f : Field) (x z : ℝ × Space) :=
  f.L * SI.light * (24 - 2*(z.1-x.1))

def charge (f : Field) (x z : ℝ × Space) :=
  cost f x z + weight f x z * defect x z

def fare (f : Field) (M : ℝ) (x z : ℝ × Space) :=
  charge f x z + M * defect x z

theorem gap (h : Before x y) (z : ℝ × Space) : defect x z ≤ defect y z := by
  have a := defect_triangle x y z
  rwa [defect_zero.mpr h,zero_add] at a

theorem weight_pos (f : Field) (hx : -1 ≤ x.1) (hz : z.1 ≤ 10) : 0 ≤ weight f x z :=
  mul_nonneg (mul_nonneg f.pos light_pos.le) (by linarith only [hx,hz])

theorem charge_split (f : Field) (h : Before x y) (hx : -1 ≤ x.1)
    (hz : z.1 ≤ 10) : charge f x z ≤ cost f x y + charge f y z := by
  have l := work_split f h z
  have v := mul_le_mul_of_nonneg_left (gap h z) (weight_pos f hx hz)
  have u : dist y.2 z.2 ≤ defect y z + SI.light*(z.1-y.1) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have p := mul_nonneg f.pos (mul_nonneg light_pos.le (sub_nonneg.mpr (Before.time h)))
  have j := mul_le_mul_of_nonneg_left u p
  have k := mul_nonneg p (dist_nonneg (x:=y.2) (y:=z.2))
  unfold charge cost square weight
  unfold weight at v
  linarith only [l,v,j,k]

theorem cost_split (f : Field) (h : Before x y) (k : Before y z) :
    cost f x z ≤ cost f x y + cost f y z := by
  have l := work_split f h z
  have p := mul_nonneg f.pos (mul_nonneg light_pos.le (sub_nonneg.mpr (Before.time h)))
  have j := mul_le_mul_of_nonneg_left (show dist y.2 z.2 ≤ SI.light*(z.1-y.1) from k) p
  have a := mul_nonneg p (dist_nonneg (x:=y.2) (y:=z.2))
  unfold cost square
  linarith only [l,j,a]

theorem fare_le (f : Field) {M : ℝ} (p : 0 ≤ M) (h : Before x y)
    (hx : -1 ≤ x.1) (hz : z.1 ≤ 10) : fare f M x z ≤ cost f x y + fare f M y z := by
  unfold fare
  rw [← add_assoc]
  exact add_le_add (charge_split f h hx hz) (mul_le_mul_of_nonneg_left (gap h z) p)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
