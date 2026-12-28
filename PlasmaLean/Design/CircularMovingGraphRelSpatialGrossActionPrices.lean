/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionMollify

/-! # Existence of measured histories with the sharp kinetic budget -/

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

theorem Data.prices (e : Data D W A M ρ S J) :
    Prices (Clock.box D) e.marginals e.bill := by
  refine ⟨e.accepted.chain.ordered,fun z hz => hz.1.2,?_,?_⟩
  · intro s u t _ _ F
    rw [e.price_eval,e.price_eval,e.price_eval]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (e.fee_int F s.property u.property) (e.fee_int F u.property t.property)).symm
  intro s t l f g m
  have k (u) := paid_limit e.region.reg (e.region.held e.law u) f.field g.continuous
  apply le_of_tendsto_of_tendsto (k s) ((k t).add_const (e.bill.quote s t f))
  filter_upwards with n
  obtain ⟨c,h⟩ := adjustedFee (Current.bump n) (Current.unit n) g.continuous m
  exact e.smooth_action c h s t l

/-- All compensated measurements on all time intervals are realized
by one law on causal histories with a bounded remainder. -/
theorem Data.measured (e : Data D W A M ρ S J) :
    let K := Clock.box D
    ∃ (_ : MeasurableSpace (Outcome K)) (μ : Measure (Outcome K)),
      BorelSpace (Outcome K) ∧ Coupled D ρ S μ (atClock K ·) ∧
      ∀ i, (∫ y, quoteTest K i y ∂μ) = i.price e.bill := by
  intro K
  obtain ⟨σ,μ,b,k,w,l⟩ := e.prices.measure
  have m (t : Time) := (atClock K t).continuous.measurable
  refine ⟨σ,μ,b,⟨e.accepted,k,m,fun y => y.1.property,?_⟩,l⟩
  intro t
  let := (e.region.held e.law t).finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (integral_map (μ:=μ) (m t).aemeasurable f.continuous.aestronglyMeasurable).trans
    (w t f.toContinuousMap)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
