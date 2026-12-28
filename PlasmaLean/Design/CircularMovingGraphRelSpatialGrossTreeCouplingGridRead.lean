/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridTimes

/-! # Reading the full and past dense records from finite schedules -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- Complete a finite list by the default rule of `place`. -/
def readBook (F : Finset Stamp) (z : ℕ → State) : Book := fun a => z (place F a)

/-- Retain the occupation state when reading a marked observation. -/
def readMark (F : Finset Stamp) (z : (ℕ → State) × State) : Marked := (readBook F z.1,z.2)

/-- Stop observations after a given time, keeping the endpoint thereafter. -/
def through (a : Stamp) (w : Book) : Book := fun b => w (min b a)

/-- Reindexing a sequence of observations is continuous. -/
theorem readBook_cont (F : Finset Stamp) : Continuous (readBook F) :=
  continuous_pi fun _ => continuous_apply _

/-- Reindexing a marked observation is continuous. -/
theorem readMark_cont (F : Finset Stamp) : Continuous (readMark F) :=
  ((readBook_cont F).comp continuous_fst).prodMk continuous_snd

/-- Restricting to past observations is continuous. -/
theorem through_cont (a : Stamp) : Continuous (through a) :=
  continuous_pi fun _ => continuous_apply _

/-- The observed past in a finite approximation is measurable in its
natural filtration at each scheduled time, even for events involving
infinitely many earlier labels. -/
theorem through_read (h : a ∈ F) :
    Measurable[observations (place F a)] (through a ∘ readBook F) :=
  by
    let : MeasurableSpace (ℕ → State) := observations (place F a)
    apply Measurable.of_eval
    intro b
    exact (known (place F (min b a))).mono (observations.mono (place_le h (min_le_right b a))) le_rfl

/-- The first coordinate of a marked readout is the readout of the history. -/
theorem readMark_first (F : Finset Stamp) (G : Measure ((ℕ → State) × State)) :
    (G.map (readMark F)).map Prod.fst = (G.map Prod.fst).map (readBook F) := by
  rw [Measure.map_map measurable_fst (readMark_cont F).measurable,
    Measure.map_map (readBook_cont F).measurable measurable_fst]
  rfl

/-- The occupation coordinate is unchanged. -/
theorem readMark_second (F : Finset Stamp) (G : Measure ((ℕ → State) × State)) :
    (G.map (readMark F)).map Prod.snd = G.map Prod.snd := by
  rw [Measure.map_map measurable_snd (readMark_cont F).measurable]
  rfl

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
