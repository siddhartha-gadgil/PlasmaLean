/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksRecord

/-! # The measured weak equation for a smooth momentum window -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}

def flow (y : SI.System W) (i : Fin 4) (w : Space → ℝ) :=
  PhaseMoment.mean (y.u i).R (Cuts.transport (y.u i).f (y.u i).V w)

/-- The source includes signed transfer across the momentum window
under acceleration and angular scattering. -/
def transfer (y : SI.System W) (i : Fin 4) (w : Space → ℝ) :=
  PhaseMoment.mean (y.u i).R
    (Cuts.forcing (y.u i).f (y.u i).S (y.u i).A (y.u i).Ω w)

def cloud (y : SI.System W) (i : Fin 4) (w : Space → ℝ) :=
  tagged i (y.u i).R (part (y.u i).f w)

def Histories (D : Set Space) (y : SI.System W) (i : Fin 4) (w : Space → ℝ) :=
  Marks.Marked D ((y.u i).moment w) (transfer y i w) (flow y i w) (cloud y i w)

theorem vacuous (k : y.Vacant t x) (i : Fin 4) (w : Space → ℝ) : flow y i w t x = 0 := by
  have e := SI.phase_test (y.u i) t x (fun p => w p • (y.u i).V p)
  rw [k i,integral_zero_measure] at e
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  filter_upwards with p
  rw [Cuts.transport,mul_smul,smul_comm]

theorem exists_data (d : D.Nonempty) (c : Clock.Window D W A (flow y i w))
    (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) :
    ∃ M, Action.Data D W A M ((y.u i).moment w) (transfer y i w) (flow y i w) := by
  obtain ⟨M,m⟩ := (y.u i).balance a
  exact ⟨M,⟨d,c,Channel.mk m
    (fun t _ => ae_of_all _ (fun x => weighted_speed y i t x a n))⟩,((y.u i).parts a).meas_mean⟩

theorem histories (d : D.Nonempty) (c : Clock.Window D W A (flow y i w))
    (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) : Histories D y i w := by
  obtain ⟨_,e⟩ := exists_data d c a n
  exact (weighted_law y i a n).lift e

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
