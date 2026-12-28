/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentDual

/-! # Positive extension with a bounded slack coordinate per current test -/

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

variable {m : Family} {j : Functional} {s t : Time}

abbrev Slack := ↥(Icc (-1:ℝ) 1)
abbrev Sample (K : Set (ℝ × Space)) := ↥(paths K) × (Leg → Slack)

def evalTime (K : Set (ℝ × Space)) (i : Time) : C(Sample K,ℝ × Space) :=
  (atTime K i).comp ContinuousMap.fst

def trial (K : Set (ℝ × Space)) (i : Leg) : C(Sample K,ℝ) where
  toFun y := work i.field (evalTime K i.a y) (evalTime K i.b y) +
    (y.2 i).val * square i.field (evalTime K i.a y) (evalTime K i.b y)
  continuous_toFun := (continuous_work i.field (evalTime K i.a).continuous
    (evalTime K i.b).continuous).add
      ((continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)).mul
        (continuous_square i.field (evalTime K i.a).continuous (evalTime K i.b).continuous))

abbrev Inputs := (Time →₀ Test) × (Leg →₀ ℝ)

def record (K : Set (ℝ × Space)) : Inputs →ₗ[ℝ] C(Sample K,ℝ) :=
  (((ContinuousMap.compCLM ℝ ℝ ContinuousMap.fst).toLinearMap).comp
    (Clock.read K)).coprod (Finsupp.lsum ℝ fun i => LinearMap.toSpanSingleton ℝ _ (trial K i))

def target (m : Family) (j : Functional) : Inputs →ₗ[ℝ] ℝ :=
  (Clock.expect m).coprod (Finsupp.lsum ℝ fun i => LinearMap.toSpanSingleton ℝ ℝ (i.price j))

def orient (a : ℝ) : Slack :=
  if 0 ≤ a then ⟨-1,by norm_num⟩ else ⟨1,by norm_num⟩

def Leg.scaleBy (i : Leg) (a : ℝ) : Leg := ⟨i.a,i.b,i.order,scale a i.field⟩

theorem Leg.scalar_value (γ : ↥(paths K)) (a : Leg →₀ ℝ) (i : Leg) :
    a i • trial K i (γ,fun k => orient (a k)) = (i.scaleBy (a i)).value γ.val := by
  change a i * (work i.field (γ.val i.a) (γ.val i.b) +
    (orient (a i)).val * square i.field (γ.val i.a) (γ.val i.b)) = _
  simp only [value,scaleBy,cost_scale,orient]
  split
  · rename_i h
    rw [abs_of_nonneg h]
    dsimp only
    ring
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h)]
  dsimp only
  ring

theorem Leg.scalar_price (j : Functional) (a : ℝ) (i : Leg) :
    a • i.price j = (i.scaleBy a).price j := by
  simp only [price,scaleBy,scale,map_smul]

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
