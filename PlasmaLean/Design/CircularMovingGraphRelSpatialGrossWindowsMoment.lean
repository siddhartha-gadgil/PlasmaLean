/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsSpacetime

/-! # The microscopic action as a smooth SI moment -/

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
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

def squared (i : Fin 4) (h : Space → ℝ) (p : Space) := ‖SI.speed i p‖^2 * h p

theorem second_moment (y : SI.System W) (i : Fin 4)
    (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) (z : ℝ × Space) :
    second (cloud y i h) z = (y.u i).moment (squared i h) z.1 z.2 := by
  rw [second,cloud,tagged,integral_map measurable_prodMk_left.aemeasurable
    (measurable_transportVelocity.norm.pow_const 2).aestronglyMeasurable,
    cap_test ((y.u i).parts a) (fun t x => ((y.u i).bd t x).mono
      (fun p hp => mul_nonneg (n p) hp.1.1))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [part,smul_eq_mul,squared,transportVelocity]
  ring

theorem Enclosed.integrable_second (l : Enclosed D y i) (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Integrable (second (cloud y i h)) (Clock.slab D 0 10) := by
  rw [show second (cloud y i h) = Function.uncurry ((y.u i).moment (squared i h)) from
    funext (second_moment y i a n)]
  exact l.integrable (h:=squared i h) (((SI.speed_smooth i).norm_sq ℝ).mul a)
    (fun p => mul_nonneg (sq_nonneg _) (n p))

def microscopic (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  ∫ z, second (cloud y i h) z ∂Clock.slab D 0 10

def occupancy (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  ∫ z, (y.u i).moment h z.1 z.2 ∂Clock.slab D 0 10

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
