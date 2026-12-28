/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentLimit

/-! # The prescribed current of the measured system pays every vector test -/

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

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Evolution D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : C(Space,Space)}

def Evolution.marginals (e : Evolution D W A M ρ S J) : Family :=
  fun u => (e.region.held e.law u).evaluate (box_compact e.region.reg)

theorem Evolution.priced (e : Evolution D W A M ρ S J) :
    Priced (Clock.box D) e.marginals e.price := by
  refine ⟨e.accepted.chain.ordered,fun z hz => hz.1.2,?_,?_⟩
  · intro s u t _ _ F
    exact (intervalIntegral.integral_add_adjacent_intervals
      (e.time F s.property u.property) (e.time F u.property t.property)).symm
  intro s t l f g m
  have k (u) := paid_limit e.region.reg (e.region.held e.law u) f g.continuous
  apply le_of_tendsto_of_tendsto (k s) ((k t).add_const (e.price s t f.v))
  filter_upwards with n
  obtain ⟨c,h⟩ := adjusted (bump n) (unit n) g.continuous m
  exact e.smooth_pay c h s t l

/-- All compensated measurements on all time intervals are realized
by one law on causal histories with a bounded remainder. -/
theorem Evolution.measured (e : Evolution D W A M ρ S J) :
    let K := Clock.box D
    ∃ (_ : MeasurableSpace (Sample K)) (μ : Measure (Sample K)),
      BorelSpace (Sample K) ∧ Coupled D ρ S μ (evalTime K ·) ∧
      ∀ i, (∫ y, trial K i y ∂μ) = i.price e.price := by
  intro K
  obtain ⟨σ,μ,b,k,w,l⟩ := e.priced.measure
  have m (t : Time) := (evalTime K t).continuous.measurable
  refine ⟨σ,μ,b,⟨e.accepted,k,m,fun y => y.1.property,?_⟩,l⟩
  intro t
  let := (e.region.held e.law t).finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (integral_map (μ:=μ) (m t).aemeasurable f.continuous.aestronglyMeasurable).trans
    (w t f.toContinuousMap)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
