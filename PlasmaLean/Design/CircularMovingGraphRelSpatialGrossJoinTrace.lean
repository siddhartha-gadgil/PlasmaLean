/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTrajectory

/-! # Measurability and endpoints of the full joined trajectory -/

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

theorem prefix_meas (n : ℕ) :
    Measurable (fun p : ℝ × Route S => prefixPath p.2 n p.1) := by
  induction n with
  | zero => exact (origin_meas.comp measurable_snd).snd
  | succ n ih =>
    have k : Measurable (fun p : ℝ × Route S => entry p.2 n) :=
      (entry_meas n).comp measurable_snd
    exact ih.add ((eval_cont.measurable.comp (measurable_fst.prodMk k)).sub
      ((left_meas.comp k).snd))

theorem trace_meas : Measurable (fun p : ℝ × Route S => trace p.2 p.1) := by
  have h : Measurable (fun p : (ℝ × Route S) × ℕ => prefixPath p.1.2 p.2 p.1.1) :=
    measurable_from_prod_countable_left fun n => prefix_meas n
  exact h.comp (measurable_id.prodMk (length_meas.comp measurable_snd))

theorem first_meas : Measurable (first (S:=S)) := origin_meas.fst

theorem last_meas : Measurable (last (S:=S)) := measurable_fst.fst

theorem Valid.trace_first (q : Valid D y i δ g H) :
    (first H,trace H (first H)) = origin H := by
  have b : first H = beginAt (entry H 0) := (q.begin q.positive).symm
  rw [b,q.agrees q.positive ⟨le_rfl,(q.pieces _ q.positive).motion.order⟩]
  exact q.initial

theorem Valid.trace_last (q : Valid D y i δ g H) :
    (last H,trace H (last H)) = H.1 := by
  refine Prod.ext ?_ ?_
  · rfl
  change trace H (last H) = H.1.2
  rw [← q.complete]
  exact (q.prefixPath le_rfl).finish.trans (congrArg Prod.snd (q.linked.2 _ rfl).symm)

theorem completed_starts (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    P.map (fun H => (first H,trace H (first H))) = starts D y i h :=
  (Measure.map_congr ((valid r j).mono fun _ q => q.trace_first)).trans (Joined.starts j)

theorem completed_ends (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    P.map (fun H => (last H,trace H (last H))) = ends D y i h :=
  (Measure.map_congr ((valid r j).mono fun _ q => q.trace_last)).trans (Joined.ends j)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
