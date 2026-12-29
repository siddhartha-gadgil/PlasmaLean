/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSurfaceLimit

/-! # Averaging the displaced surface readings over path length -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

namespace Surface

variable (b : Surface D) (a : Probes D)

theorem slice_cont {g : Space → ℝ} (c : Continuous g)
    (r : ∀ x, g x ∈ Icc (0:ℝ) 1) (v : Space) :
    Continuous (fun u => ∫ q, b.sample g u v q ∂cellMeasure) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_integral_filter_of_dominated_convergence (fun q => b.jac q * ‖v‖)
    (.of_forall fun _ => b.sample_measurable c _ v)
    (.of_forall fun _ => ae_of_all _ (b.sample_bound r _ v)) (b.ij.mul_const _)
  filter_upwards with q
  exact (show Continuous (fun s => b.sample g s v q) by unfold sample; fun_prop).continuousAt

def average (g : Space → ℝ) (t : ℝ) (v : Space) :=
  ∫ s in Ioc (0:ℝ) 1, (∫ q, b.sample g (t*s) v q ∂cellMeasure)

theorem average_limit (v : Space) :
    Tendsto (fun t => b.average (a.g t) t v) (𝓝[>] 0) (𝓝 (b.loss v)) := by
  have l : (∫ _s in Ioc (0:ℝ) 1, b.loss v) = b.loss v := by simp
  rw [← l]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ q, b.jac q * ‖v‖ ∂cellMeasure) _ _ (integrable_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact b.slice_limit a hs.1 v
  · filter_upwards [Prompt.short_time] with t h
    exact ((b.slice_cont (a.smooth _ h).continuous (a.range _ h) v).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  filter_upwards [Prompt.short_time] with t h
  exact ae_of_all _ fun s => norm_integral_le_of_norm_le (b.ij.mul_const _)
    (ae_of_all _ (b.sample_bound (a.range _ h) (t*s) v))

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
