/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionPrices

/-! # Reading off the kinetic constraint from the one-sided coordinates -/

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

def kineticFee : Fee where
  field := ⟨0,0,le_rfl,by intro x y; simp⟩
  rate := 1
  pos := zero_le_one

theorem lower_trial (s t : Time) (st : s ≤ t) (y : Outcome K) :
    residual (atClock K t y - atClock K s y) ≤
      quoteTest K ⟨s,t,st,kineticFee⟩ y := by
  let i : Ticket := ⟨s,t,st,kineticFee⟩
  have p : (1-(y.2 i).val)/2 ≤ 1 := by linarith only [(y.2 i).property.1]
  have m : Before (atClock K s y) (atClock K t y) := y.1.property.2 _ _ st
  have l := mul_le_mul_of_nonpos_right p (before_nonpos m)
  simpa [quoteTest,Current.work,square,i,kineticFee] using l

theorem kinetic_price (e : Data D W A M ρ S J) (s t : Time) (st : s ≤ t) :
    (⟨s,t,st,kineticFee⟩ : Ticket).price e.bill =
      ∫ u in s.val..t.val, deficit D ρ J u := by
  simp only [Ticket.price,Bill.quote,kineticFee,map_zero,zero_add,one_mul]
  rfl

def Budget (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (Z : Time → Y → ℝ × Space) :=
  ∀ s t : Time, s ≤ t →
    (∫ y, residual (Z t y-Z s y) ∂μ) ≤ ∫ u in s.val..t.val, deficit D ρ J u

theorem Data.read_energy (e : Data D W A M ρ S J)
    [MeasurableSpace (Outcome (Clock.box D))] [BorelSpace (Outcome (Clock.box D))]
    {μ : Measure (Outcome (Clock.box D))} [IsFiniteMeasure μ]
    (l : ∀ i, (∫ y, quoteTest (Clock.box D) i y ∂μ) = i.price e.bill) :
    Budget D ρ J μ (atClock (Clock.box D) ·) := by
  let K := Clock.box D
  let : CompactSpace ↥(paths K) :=
    isCompact_iff_compactSpace.mp (compact_paths (box_compact e.region.reg))
  intro s t st
  let i : Ticket := ⟨s,t,st,kineticFee⟩
  have a : Continuous (fun y => residual (atClock K t y - atClock K s y)) :=
    residual_continuous.comp ((atClock K t).continuous.sub (atClock K s).continuous)
  rw [← kinetic_price e s t st,← l i]
  exact integral_mono
    (integrableOn_univ.mp (a.continuousOn.integrableOn_compact isCompact_univ))
    (integrableOn_univ.mp ((quoteTest K i).continuous.continuousOn.integrableOn_compact isCompact_univ))
    (lower_trial s t st)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
