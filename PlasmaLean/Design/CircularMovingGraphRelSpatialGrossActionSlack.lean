/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionDual

/-! # A single auxiliary coordinate implements a one-sided energy budget -/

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

variable {m : Family} {j : Bill} {s t : Time}

abbrev Outcome (K : Set (ℝ × Space)) := ↥(paths K) × (Ticket → Slack)

def atClock (K : Set (ℝ × Space)) (i : Time) : C(Outcome K,ℝ × Space) :=
  (atTime K i).comp ContinuousMap.fst


/-- The endpoint +1 is the positive displacement error without
energy. At −1 the full energy and negative error are both charged. -/
def quoteTest (K : Set (ℝ × Space)) (i : Ticket) : C(Outcome K,ℝ) where
  toFun y := work i.field.field (atClock K i.a y) (atClock K i.b y) +
    (y.2 i).val * square i.field.field (atClock K i.a y) (atClock K i.b y) +
    ((1-(y.2 i).val)/2)*i.field.rate * residual (atClock K i.b y - atClock K i.a y)
  continuous_toFun := by
    have a := (atClock K i.a).continuous
    have b := (atClock K i.b).continuous
    have h : Continuous (fun y : Outcome K => (y.2 i).val) :=
      continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
    exact ((continuous_work _ a b).add (h.mul (continuous_square _ a b))).add
      ((((continuous_const.sub h).div_const _).mul continuous_const).mul
        (residual_continuous.comp (b.sub a)))

abbrev Instrument := (Time →₀ Test) × (Ticket →₀ ℝ)

def instrument (K : Set (ℝ × Space)) : Instrument →ₗ[ℝ] C(Outcome K,ℝ) :=
  (((ContinuousMap.compCLM ℝ ℝ ContinuousMap.fst).toLinearMap).comp
    (Clock.read K)).coprod (Finsupp.lsum ℝ fun i => LinearMap.toSpanSingleton ℝ _ (quoteTest K i))

def charges (m : Family) (j : Bill) : Instrument →ₗ[ℝ] ℝ :=
  (Clock.expect m).coprod (Finsupp.lsum ℝ fun i => LinearMap.toSpanSingleton ℝ ℝ (i.price j))

def Ticket.scaleBy (i : Ticket) (a : ℝ) : Ticket := ⟨i.a,i.b,i.order,i.field.scaleBy a⟩

theorem Ticket.scalar_value (γ : ↥(paths K)) (a : Ticket →₀ ℝ) (i : Ticket) :
    a i • quoteTest K i (γ,fun k => Current.orient (a k)) = (i.scaleBy (a i)).value γ.val := by
  change a i * (work i.field.field (γ.val i.a) (γ.val i.b) +
    (Current.orient (a i)).val * square i.field.field (γ.val i.a) (γ.val i.b) +
    ((1-(Current.orient (a i)).val)/2)*i.field.rate * residual (γ.val i.b - γ.val i.a)) = _
  simp only [value,scaleBy,Fee.cost,Fee.scaleBy,cost_scale,Current.orient]
  split
  · rename_i h
    rw [abs_of_nonneg h,max_eq_right h]
    dsimp only
    ring
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),max_eq_left (le_of_not_ge h)]
  dsimp only
  ring

theorem Ticket.scalar_price (j : Bill) (a : ℝ) (i : Ticket) :
    (i.scaleBy a).price j ≤ a • i.price j := j.scale i.order _ _

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
