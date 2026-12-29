/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointStitch

/-! # At fixed times subdivision preserves the full active parent law -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


/-- Keep the entire original outcome, including the Brownian sample. -/
def alive (μ : Measure Piece) (t : ℝ) :=
  (μ.restrict (live t)).map Prod.fst

theorem alive_add (μ ν : Measure Piece) (t : ℝ) :
    alive (μ + ν) t = alive μ t + alive ν t := by
  rw [alive,Measure.restrict_add,Measure.map_add _ _ measurable_fst]
  rfl

theorem alive_map (ν : Measure Attempt) {f : Attempt → Piece} (m : Measurable f)
    (e : ∀ a, (f a).1 = a.2.1) (t : ℝ) :
    alive (ν.map f) t = (ν.restrict (f ⁻¹' live t)).map (fun a => a.2.1) := by
  rw [alive,Measure.restrict_map m (live_meas t),Measure.map_map measurable_fst m]
  exact congrArg (Measure.map · (ν.restrict (f ⁻¹' live t))) (funext e)

def prior (t : ℝ) : Set Attempt := {a | a.1.1 < t}

theorem prior_meas (t : ℝ) : MeasurableSet (prior t) :=
  measurableSet_lt measurable_fst.fst measurable_const

theorem earlier_alive [IsFiniteMeasure μ] (m : Measurable r) (t : ℝ) :
    earlier ⁻¹' live t =ᵐ[accepted r μ] (prior t)ᶜ ∩ (Prod.snd ⁻¹' live t) := by
  filter_upwards [inside m] with a h
  change a.2.2.1 ≤ t ∧ t ≤ a.1.1 ↔ ¬ a.1.1 < t ∧ a.2.2.1 ≤ t ∧ t ≤ a.2.2.2
  exact ⟨fun k => ⟨not_lt.mpr k.2,k.1,k.2.trans h.2.le⟩,
    fun k => ⟨k.2.1,not_lt.mp k.1⟩⟩

theorem later_alive [IsFiniteMeasure μ] (m : Measurable r) (t : ℝ) :
    later ⁻¹' live t =ᵐ[accepted r μ] prior t ∩ (Prod.snd ⁻¹' live t) := by
  filter_upwards [inside m,accepted_ne (f:=fun _ => t) measurable_const] with a h n
  change a.1.1 ≤ t ∧ t ≤ a.2.2.2 ↔ a.1.1 < t ∧ a.2.2.1 ≤ t ∧ t ≤ a.2.2.2
  exact ⟨fun k => ⟨lt_of_le_of_ne k.1 n,h.1.le.trans k.1,k.2⟩,
    fun k => ⟨k.1.le,k.2.2⟩⟩

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
