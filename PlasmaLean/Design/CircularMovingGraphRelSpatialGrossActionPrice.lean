/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionFee

/-! # Signed work and centered action intervals -/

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


def expense (f : Fee) (x y : ℝ × Space) :=
  work f.field x y + f.rate*residual (y-x)

def Compensated (f : Fee) (g : ℝ × Space → ℝ) :=
  ∀ x y : ℝ × Space, -1 ≤ x.1 → Before x y → g x ≤ g y + expense f x y

structure Bill where
  linear : Current.Functional
  action : Time → Time → ℝ
  sign : ∀ s t, s ≤ t → action s t ≤ 0

def Bill.quote (j : Bill) (s t : Time) (f : Fee) :=
  j.linear s t f.field.v + f.rate * j.action s t

theorem Bill.sum {ι : Type} (j : Bill) (s t : Time) (T : Finset ι) (f : ι → Fee) :
    j.quote s t (collect T f) = ∑ i ∈ T, j.quote s t (f i) := by
  simp only [Bill.quote,collect,Current.combine,map_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem Bill.scale (j : Bill) {s t : Time} (st : s ≤ t) (a : ℝ) (f : Fee) :
    j.quote s t (f.scaleBy a) ≤ a * j.quote s t f := by
  simp only [Bill.quote,Fee.scaleBy,Current.scale,map_smul,smul_eq_mul,mul_add,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (le_max_right _ _)
    (mul_nonpos_of_nonneg_of_nonpos f.pos (j.sign s t st)))

structure Prices (K : Set (ℝ × Space)) (m : Family) (j : Bill) : Prop where
  base : Clock.Ordered K m
  time : ∀ z ∈ K, z.1 ≤ 10
  increments : ∀ s u t, s ≤ u → u ≤ t → ∀ f,
    j.quote s t f = j.quote s u f + j.quote u t f
  pays : ∀ s t, s ≤ t → ∀ (f : Fee) (g : Test), Compensated f g →
    m s g ≤ m t g + j.quote s t f

variable {Y : Type} [TopologicalSpace Y] {p q : Y → ℝ × Space}

theorem Fee.continuous_cost (f : Fee) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => f.cost (p u) (q u)) :=
  (Current.continuous_cost f.field a b).add
    (continuous_const.mul (residual_continuous.comp (b.sub a)))

theorem Fee.continuous_charge (f : Fee) (a : Continuous p) (b : Continuous q) :
    Continuous (fun u => f.charge (p u) (q u)) :=
  (Current.continuous_charge f.field a b).add
    (continuous_const.mul (residual_continuous.comp (b.sub a)))

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
