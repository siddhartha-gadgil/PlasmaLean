/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSources

/-! # Finiteness of the incoming, removed and occupied plasma laws -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- A time slice has finite mass for every regular spatial domain. -/
theorem sample_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    IsFiniteMeasure (sample D y i t) := by
  have h : Continuous (scalar (1 : Space → ℝ)) :=
    (continuous_const (y:=(1:ℝ))).smul continuous_const
  have b : Integrable (density y i 1 t) (phaseBox D y i) := by
    refine (box_test d ((y.u i).parts (h:=1) contDiff_const) h t).1.congr ?_
    filter_upwards with z
    exact one_mul _
  have : IsFiniteMeasure (phaseStock D y i 1 t) :=
    isFiniteMeasure_withDensity_ofReal b.hasFiniteIntegral
  unfold sample
  infer_instance

/-- The initial law includes the positive part of the phase source. -/
theorem incoming_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsFiniteMeasure (incoming D y i r s) := by
  have := sample_finite d y i r
  have : IsFiniteMeasure (weight (box D y i r s) (signed y i)) :=
    isFiniteMeasure_withDensity_ofReal (signed_int d y i r s).hasFiniteIntegral
  unfold incoming
  infer_instance

/-- The terminal law includes the negative part of the phase source. -/
theorem outgoing_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsFiniteMeasure (outgoing D y i r s) := by
  have := sample_finite d y i s
  have : IsFiniteMeasure (weight (box D y i r s) (-signed y i)) :=
    isFiniteMeasure_withDensity_ofReal (signed_int d y i r s).neg.hasFiniteIntegral
  unfold outgoing
  infer_instance

/-- Total occupation is finite on every bounded pulse interval. -/
theorem occupied_finite (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsFiniteMeasure (occupied D y i r s) :=
  isFiniteMeasure_withDensity_ofReal (plasma_int d y i r s).hasFiniteIntegral

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
