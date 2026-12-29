/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductWiener

/-! # Wiener covariance against every earlier bounded observation -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
variable {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {𝒢 : Filtration I mΩ'} {B : I → Ω' → ℝ} {r : Ω × ℝ → ℝ}

theorem lab_duration (a : v ≤ w) :
    (∫ _t in Ioc v.val w.val, (1:ℝ)) = w.val - v.val := by
  simp [Real.volume_real_Ioc_of_le (show v.val ≤ w.val from a)]

theorem wiener_bracket :
    Covariation (labClock WienerLaw) wienerPast wienerValue wienerValue 1 := by
  refine lab_criterion wiener_martingale wiener_martingale (integrable_const _) ?_
  intro v w a f m
  let Y (z : WienerPath) := (wienerValue w z - wienerValue v z)^2
  have d : Integrable Y WienerLaw := (wiener_martingale.change_two v w).integrable_sq
  have b := condExp_mul_of_stronglyMeasurable_left m.adapted (m.integrable d) d
  simp only [Pi.one_apply,lab_duration a,← sq]
  change (∫ z, (f*Y) z ∂WienerLaw) = _
  rw [← integral_condExp (f:=f*Y) (wienerPast.le v)]
  exact integral_congr_ae (b.trans (EventuallyEq.rfl.mul (wiener_variance a)))

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
