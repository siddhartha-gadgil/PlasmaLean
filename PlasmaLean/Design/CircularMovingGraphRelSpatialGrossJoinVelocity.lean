/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRecord

/-! # The Borel distribution of actual velocities in spacetime -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}

/-- The derivative is observed only in the active population. -/
def velocityAt (X : Y → ℝ → Space) (p : ℝ × Y) : Event × Space :=
  ((p.1,X p.2 p.1),deriv (X p.2) p.1)

def velocities (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space) :=
  (Action.population μ B E).map (velocityAt X)

structure Observable (B E : Y → ℝ) (X : Y → ℝ → Space) : Prop where
  begins : Measurable B
  ends : Measurable E
  joint : Measurable (velocityAt X)

theorem window_meas (a : Segments D y i w v δ) : Observable a.B a.E a.X :=
  ⟨a.lift.paths.birth,a.lift.paths.stop,
    (observedAt_meas a.lift.paths).prodMk (Current.velocity a.lift.paths)⟩

theorem piece_meas :
    Observable (beginAt (S:=S)) endAt (fun u => path u) := by
  have m : Continuous (fun p : Piece S × ℝ => path p.1 p.2) :=
    eval_cont.comp continuous_swap
  exact ⟨begin_meas,end_meas,(measurable_fst.prodMk eval_cont.measurable).prodMk
    ((measurable_deriv_with_param (f:=fun u => path u) m).comp measurable_swap)⟩

theorem prefix_continuous (H : Route S) (n : ℕ) : Continuous (prefixPath H n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add ((path (entry H n)).continuous.sub continuous_const)

theorem trace_observable : Observable (first (S:=S)) last trace := by
  let f (H : Route S) : C(ℝ,Space) := ⟨trace H,prefix_continuous H _⟩
  have m : Measurable f := ContinuousMap.measurable_iff_eval.mpr
    (fun _ => trace_meas.comp (measurable_const.prodMk measurable_id))
  have c : Continuous (Function.uncurry (fun z : C(ℝ,Space) => (z : ℝ → Space))) :=
    continuous_eval
  exact ⟨first_meas,last_meas,(measurable_fst.prodMk trace_meas).prodMk
    ((measurable_deriv_with_param c).comp ((m.comp measurable_snd).prodMk measurable_fst))⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
