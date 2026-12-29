/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagCompletion

/-! # The thermal SDE still holds given the reaction history at conversion -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 256


namespace Helium

variable {s : FourTracks D y b P w α} (q : Helium s)


open Stochastic

/-- On the thermal trajectory we may reveal the previous four
histories and the reset mark, in addition to the evolving thermal
observations. We do not condition the earlier trajectories on future
thermal observations. -/
def history := Tags.past ConversionMark

/-- The joint standard driver, with the prior histories already known. -/
def brownian := fun j => liftLeft ConversionMark (q.driver j)

/-- A full driver and square-integral representation in this larger
filtration, including the uniform-in-time approximation in probability. -/
structure Causal (q : Helium s) : Prop where
  standard : Levy.Standard q.joint history q.brownian
  gaussian : ∀ t v : I, ∀ e : t ≤ v, ∀ E : Set Converted,
    MeasurableSet[history t] E →
    (q.joint.restrict E).map (Levy.increment q.driver t v ∘ Prod.fst) =
      q.joint E • Levy.normal e
  integral : ∀ j, SquareRow (labClock q.joint) history q.brownian
    (fun k => extendedSigma y 3 j k ∘ Prod.map Prod.fst id)
    (liftLeft ConversionMark (original (noise y 3 j)))
  equation : ∀ᵐ z ∂q.joint, Motion y 3 z.1.1 ∧
    IntegrableOn (pathDrift y 3 z.1.1) (lived z.1.1) ∧
    ∀ v w : I, v ≤ w →
      particleMomentum z.1.1 w.val - particleMomentum z.1.1 v.val =
        (∫ t in Ioc v.val w.val ∩ lived z.1.1, pathDrift y 3 z.1.1 t) +
          (pathNoise y 3 w z.1.1 - pathNoise y 3 v z.1.1)

theorem causal : Causal q := by
  have := q.thermal.finite
  have := q.markov
  have p : Levy.Standard (enlargedLaw q.law) enlargedPast q.driver := q.thermal.driver
  exact ⟨Tags.standard p,fun _ _ e _ h => Tags.brownian p e h,
    fun j => Tags.completion p (q.thermal.integral j),
    Tags.inherits q.thermal.equation_on_product⟩

end Helium

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
