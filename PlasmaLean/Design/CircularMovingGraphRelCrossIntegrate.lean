/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossFluence

/-! # Uniform detector bound and angular integration of the limit -/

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


namespace Grey


open Bath Aperture

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L C t b : ℝ} {D : Set Space} (r : Regime m S R L)
include r

variable (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (hb : b ∈ Icc 0 (S 0)) (ht : t ∈ Icc (0:ℝ) 10)

include pc k hb ht

theorem side_bound (out : Bool) {h : ℝ} (ph : 0 < h) (hs : 2*SI.light*h ≤ 1)
    (n : Direction) :
    m.sideRate D b t out h n ∈ Icc 0 ((L+R)*t*C*(2*SI.light)) := by
  have u : ‖velocity n‖ < 2*SI.light := by rw [velocity_norm]; linarith only [light_pos]
  exact sample_small pc k (r.rayFluence_range hb ht n) u out ph hs

include reg

theorem ray_limit (out : Bool) (n : Direction) :
    Tendsto (fun h => m.sideRate D b t out h n) (𝓝[>] 0) (𝓝 (m.rayFlux D b t out n)) ∧
    m.rayFlux D b t out n ∈ Icc 0 ((L+R)*t*C*(2*SI.light)) := by
  have u : ‖velocity n‖ < 2*SI.light := by rw [velocity_norm]; linarith only [light_pos]
  have c : Continuous (m.rayFluence b t n) :=
    m.continuous_fluence _ _ _ continuous_id continuous_const
  exact oneWay_limit reg pc k c (r.rayFluence_range hb ht n) u out

theorem gross_limit (out : Bool) :
    Tendsto (fun h => ∫ n, m.sideRate D b t out h n ∂isotropic)
      (𝓝[>] 0) (𝓝 (m.grossFlux D b t out)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (L+R)*t*C*(2*SI.light))
    (.of_forall fun h => (m.side_measurable reg.op.measurableSet b t out h).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun n => (r.ray_limit reg pc k hb ht out n).1)
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (one_div_pos.mpr (mul_pos two_pos light_pos))]
    with h hh
  refine .of_forall fun n => ?_
  have z := r.side_bound pc k hb ht out hh.1 ((lt_div_iff₀' (mul_pos two_pos light_pos)).mp hh.2).le n
  rw [Real.norm_of_nonneg z.1]
  exact z.2

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
