/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionData

/-! # Interval costs integrated against the prescribed SI current -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Data D W A M ρ S J)

def feeRate (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space)
    (F : Fee) (t : ℝ) :=
  reading D J F.field.v t + F.rate * deficit D ρ J t

theorem Data.fee_int (e : Data D W A M ρ S J) (F : Fee) (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (feeRate D ρ J F) volume a b :=
  (e.time F.field.v ha hb).add ((e.time_debt ha hb).const_mul _)

theorem Data.fee_space (e : Data D W A M ρ S J) (F : Fee) (hs : s ∈ I) :
    IntegrableOn (fun x => ⟪F.field.v x,J s x⟫ + F.rate*debt ρ J s x) D :=
  (e.space F.field.v hs).add ((e.space_debt hs).const_mul _)

theorem Data.fee_eval (e : Data D W A M ρ S J) (F : Fee) (hs : s ∈ I) :
    feeRate D ρ J F s = ∫ x in D, ⟪F.field.v x,J s x⟫ + F.rate*debt ρ J s x := by
  rw [integral_add (e.space F.field.v hs) ((e.space_debt hs).const_mul _),integral_const_mul]
  rfl

def Data.bill (e : Data D W A M ρ S J) : Bill where
  linear := e.price
  action := fun s t => ∫ u in s.val..t.val, deficit D ρ J u
  sign := by
    intro s t st
    rw [intervalIntegral.integral_of_le st]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have q : u ∈ I := ⟨s.property.1.trans hu.1.le,hu.2.trans t.property.2⟩
    exact integral_nonpos_of_ae ((e.causal q).mono fun _ h => residual_nonpos h)

theorem Data.price_eval (e : Data D W A M ρ S J) (s t : Time) (F : Fee) :
    e.bill.quote s t F = ∫ u in s.val..t.val, feeRate D ρ J F u := by
  unfold feeRate
  rw [intervalIntegral.integral_add (e.time F.field.v s.property t.property)
    ((e.time_debt s.property t.property).const_mul _),intervalIntegral.integral_const_mul]
  rfl

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
