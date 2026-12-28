/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingClockExact

/-! # Including future births and past removals in a common input population -/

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
variable {K L : Kernel State State}

/-- States whose whole contribution on the given interval is waiting
for a future birth or remaining fixed after an earlier removal. -/
def passive (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Measure State :=
  weight (box D y i s 10) (signed y i) + weight (box D y i 0 r) (-signed y i)

/-- A deterministic snapshot augmented by the phase births still to come
and the phase removals already made. All three are positive measures. -/
def snapshot (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) : Measure State :=
  sample D y i t + passive D y i t t

/-- Every density with respect to the slab reference measure splits
additively at deterministic times. -/
theorem weight_cut (d : Regular D) (y : SI.System W) (i : Fin 4)
    (h : State → ℝ) (l : r ≤ t) (m : t ≤ s) :
    weight (box D y i r s) h =
      weight (box D y i r t) h + weight (box D y i t s) h := by
  have := phase_finite d y i
  have j : Disjoint (Ioc r t) (Ioc t s) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [weight,box,← Ioc_union_Ioc_eq_Ioc l m,Measure.restrict_union j measurableSet_Ioc,
    Measure.add_prod,withDensity_add_measure]
  rfl

/-- The common input snapshot splits into genuine inputs and the part
kept fixed throughout the interval. -/
theorem snapshot_start (d : Regular D) (y : SI.System W) (i : Fin 4)
    (k : s ∈ I) (l : r ≤ s) :
    snapshot D y i r = incoming D y i r s + passive D y i r s := by
  unfold snapshot incoming passive
  rw [weight_cut d y i (signed y i) l k.2]
  ac_rfl

/-- The same fixed mass suffices on the terminal side. -/
theorem snapshot_end (d : Regular D) (y : SI.System W) (i : Fin 4)
    (j : r ∈ I) (l : r ≤ s) :
    snapshot D y i s = outgoing D y i r s + passive D y i r s := by
  unfold snapshot outgoing passive
  rw [weight_cut d y i (-signed y i) j.1 l]
  ac_rfl

/-- Total mass contributed by all such frozen states is finite. -/
theorem passive_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsFiniteMeasure (passive D y i r s) := by
  have : IsFiniteMeasure (weight (box D y i s 10) (signed y i)) :=
    isFiniteMeasure_withDensity_ofReal (signed_int d y i s 10).hasFiniteIntegral
  have : IsFiniteMeasure (weight (box D y i 0 r) (-signed y i)) :=
    isFiniteMeasure_withDensity_ofReal (signed_int d y i 0 r).neg.hasFiniteIntegral
  unfold passive
  infer_instance

/-- Each supplemented snapshot is a finite measure. -/
theorem snapshot_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    IsFiniteMeasure (snapshot D y i t) := by
  have := passive_finite d y i t t
  have := sample_finite d y i t
  unfold snapshot
  infer_instance

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
