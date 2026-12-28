/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionRecord

/-! # Recovering instantaneous ensemble speeds from finite displacements -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

theorem has_derivative (h : SpatialLaw D ρ S μ B E X) :
    ∀ᵐ t : ℝ, ∀ᵐ y ∂μ, DifferentiableAt ℝ (X y) t := by
  let := h.finite
  let v (y : Y) : C(ℝ,Space) := ⟨X y,(h.motion y).continuous⟩
  have m : Measurable v := ContinuousMap.measurable_iff_eval.mpr (slice_meas h)
  have c : Continuous (Function.uncurry (fun z : C(ℝ,Space) => (z : ℝ → Space))) :=
    continuous_eval
  have a : MeasurableSet {p : ℝ × Y | DifferentiableAt ℝ (X p.2) p.1} :=
    (measurableSet_of_differentiableAt_with_param ℝ c).preimage
      ((m.comp measurable_snd).prodMk measurable_fst)
  exact (Measure.ae_ae_comm a).mpr
    (ae_of_all _ fun y => (Current.lipschitz (h.motion y)).ae_differentiableAt)

theorem average_speed_limit (h : SpatialLaw D ρ S μ B E X)
    (u : ∀ᵐ y ∂μ, DifferentiableAt ℝ (X y) s) :
    Tendsto (fun r : ℝ => ∫ y, ‖chord X s (s+r) y‖^2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, ‖deriv (X y) s‖^2 ∂μ)) := by
  let := h.finite
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => SI.light^2)
    _ _ (integrable_const _)
  · filter_upwards [u] with y hy
    have k := hy.hasDerivAt.tendsto_slope_zero_right.norm.pow 2
    simpa only [chord,barycentre,add_sub_cancel_left] using k
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (chord_int h (le_add_of_nonneg_right (show 0 < r from hr).le)).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with r hr
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (chord_bound h (le_add_of_nonneg_right (show 0 < r from hr).le) y) 2

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
