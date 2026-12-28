/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionKinetic

/-! # Pricing signed displacement and nonnegative kinetic action together -/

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


/-- The linear test can point either way. The action multiplier has
one sign because kinetic energy is constrained from above. -/
structure Fee where
  field : Current.Field
  rate : ℝ
  pos : 0 ≤ rate

def Fee.scaleBy (f : Fee) (a : ℝ) : Fee where
  field := Current.scale a f.field
  rate := max 0 a * f.rate
  pos := mul_nonneg (le_max_left _ _) f.pos

def collect {ι : Type} (T : Finset ι) (f : ι → Fee) : Fee where
  field := Current.combine T (fun i => (f i).field)
  rate := ∑ i ∈ T, (f i).rate
  pos := Finset.sum_nonneg fun i _ => (f i).pos

def Fee.cost (f : Fee) (x y : ℝ × Space) :=
  Current.cost f.field x y + f.rate*residual (y-x)

def Fee.charge (f : Fee) (x y : ℝ × Space) :=
  Current.charge f.field x y + f.rate*residual (y-x)

theorem Fee.self (f : Fee) (x) : f.cost x x = 0 := by
  simp only [Fee.cost,Current.cost_self,sub_self,residual_zero,mul_zero,add_zero]

theorem collect_cost {ι : Type} (T : Finset ι) (f : ι → Fee) (x y) :
    (collect T f).cost x y = ∑ i ∈ T, (f i).cost x y := by
  simp only [Fee.cost,collect,Current.cost_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem Fee.triangle (f : Fee) (x y z : ℝ × Space) :
    f.rate * residual (z-x) ≤ f.rate * residual (y-x) + f.rate * residual (z-y) := by
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ f.pos
  simpa only [add_comm (y-x),sub_add_sub_cancel] using residual_add (y-x) (z-y)

theorem Fee.split (f : Fee) (h : Before x y) (k : Before y z) :
    f.cost x z ≤ f.cost x y + f.cost y z := by
  unfold Fee.cost
  rw [add_add_add_comm]
  exact add_le_add (Current.cost_split _ h k) (f.triangle _ _ _)

theorem Fee.divide (f : Fee) (h : Before x y) (hx : -1 ≤ x.1)
    (hz : z.1 ≤ 10) : f.charge x z ≤ f.cost x y + f.charge y z := by
  unfold Fee.cost Fee.charge
  rw [add_add_add_comm]
  exact add_le_add (Current.charge_split _ h hx hz) (f.triangle _ _ _)

theorem Fee.clear (f : Fee) (h : Clock.defect x y = 0) : f.charge x y = f.cost x y := by
  simp only [Fee.charge,Current.charge,h,mul_zero,add_zero,Fee.cost]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
