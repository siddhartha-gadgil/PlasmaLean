/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinObservable
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsSequence

/-! # Standard Borel coding of measured windows -/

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


abbrev Event := ℝ × Space
abbrev Piece (S : Finset Space) := S × ℝ × ℝ × C(ℝ,Space)
abbrev Route (S : Finset Space) := Trail Event (Piece S)

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}

def beginAt (u : Piece S) := u.2.1

def endAt (u : Piece S) := u.2.2.1

def path (u : Piece S) := u.2.2.2

def left (u : Piece S) : Event := (beginAt u,path u (beginAt u))

def right (u : Piece S) : Event := (endAt u,path u (endAt u))

theorem begin_meas : Measurable (beginAt (S:=S)) := measurable_snd.fst

theorem end_meas : Measurable (endAt (S:=S)) := measurable_snd.snd.fst

theorem path_meas : Measurable (path (S:=S)) := measurable_snd.snd.snd

theorem eval_cont : Continuous (fun p : ℝ × Piece S => path p.2 p.1) :=
  continuous_eval.comp (continuous_snd.snd.snd.snd.prodMk continuous_fst)

theorem left_meas : Measurable (left (S:=S)) :=
  begin_meas.prodMk (eval_cont.measurable.comp (begin_meas.prodMk measurable_id))

theorem right_meas : Measurable (right (S:=S)) :=
  end_meas.prodMk (eval_cont.measurable.comp (end_meas.prodMk measurable_id))

def encode (a : ∀ v : S, Segments D y i (g v) v δ) (v : S) (u : (a v).Y) : Piece S :=
  (v,(a v).B u,(a v).E u,⟨(a v).X u,((a v).lift.paths.motion u).continuous⟩)

theorem encode_meas (v : S) : Measurable (encode a v) := by
  have b := (a v).lift.paths
  apply measurable_const.prodMk
  apply b.birth.prodMk
  apply b.stop.prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact b.joint.comp (measurable_const.prodMk measurable_id)

def poolLaw (a : ∀ v : S, Segments D y i (g v) v δ) :=
  ∑ v : S, (a v).μ.map (encode a v)

instance finite_pool : IsFiniteMeasure (poolLaw a) := by
  let (v : S) := (a v).lift.paths.finite
  unfold poolLaw
  infer_instance

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
