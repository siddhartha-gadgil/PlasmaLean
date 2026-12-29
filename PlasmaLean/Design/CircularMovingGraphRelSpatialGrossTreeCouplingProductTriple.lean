/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductStandard

/-! # Three independent Wiener coordinates on a canonical auxiliary space -/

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

abbrev WienerTriple := WienerPath × WienerPath × WienerPath

abbrev tripleLaw := WienerLaw.prod (WienerLaw.prod WienerLaw)

def triplePast := jointPast wienerPast (jointPast wienerPast wienerPast)

def brownian : Fin 3 → I → WienerTriple → ℝ :=
  ![liftLeft (WienerPath × WienerPath) wienerValue,
    liftRight WienerPath (liftLeft WienerPath wienerValue),
    liftRight WienerPath (liftRight WienerPath wienerValue)]

theorem brownian_diagonal (j : Fin 3) :
    Covariation (labClock tripleLaw) triplePast (brownian j) (brownian j) 1 := by
  fin_cases j
  · exact wiener_bracket.lift_left (jointPast wienerPast wienerPast)
  · exact (wiener_bracket.lift_left wienerPast).lift_right wienerPast
  exact (wiener_bracket.lift_right wienerPast).lift_right wienerPast

theorem brownian_martingale (j : Fin 3) :
    SquareMartingale triplePast tripleLaw (brownian j) := (brownian_diagonal j).left

theorem brownian_zero_one :
    Covariation (labClock tripleLaw) triplePast (brownian 0) (brownian 1) 0 :=
  independent_covariance wiener_martingale (wiener_martingale.left wienerPast)

theorem brownian_zero_two :
    Covariation (labClock tripleLaw) triplePast (brownian 0) (brownian 2) 0 :=
  independent_covariance wiener_martingale (wiener_martingale.right wienerPast)

theorem brownian_one_two :
    Covariation (labClock tripleLaw) triplePast (brownian 1) (brownian 2) 0 :=
  (independent_covariance wiener_martingale wiener_martingale).lift_right wienerPast

theorem brownian_identity (j k : Fin 3) :
    Covariation (labClock tripleLaw) triplePast (brownian j) (brownian k)
      (fun _ => if j = k then 1 else 0) := by
  fin_cases j <;> fin_cases k
  · exact brownian_diagonal 0
  · exact brownian_zero_one
  · exact brownian_zero_two
  · exact brownian_zero_one.flip
  · exact brownian_diagonal 1
  · exact brownian_one_two
  · exact brownian_zero_two.flip
  · exact brownian_one_two.flip
  exact brownian_diagonal 2

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
