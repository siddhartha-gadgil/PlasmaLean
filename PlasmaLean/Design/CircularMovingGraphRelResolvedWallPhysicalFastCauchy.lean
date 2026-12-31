/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRotation

/-! # Completeness for uniformly controlled phase trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

theorem cauchy_curve {F : ℕ → ℝ → Square} {a : ℕ → ℝ}
    (cont : ∀ n, Continuous (F n)) (l : Tendsto a atTop (𝓝 0))
    (step : ∀ n m, ∀ t ∈ Icc (0:ℝ) 10, dist (F n t) (F m t) ≤ a n + a m) :
    ∃ Y : ℝ → Square, ContinuousOn Y (Icc (0:ℝ) 10) ∧
      (∀ t ∈ Icc (0:ℝ) 10, Tendsto (fun n => F n t) atTop (𝓝 (Y t))) ∧
      ∀ n, ∀ t ∈ Icc (0:ℝ) 10, dist (F n t) (Y t) ≤ a n := by
  have m (t : ℝ) : ∃ y : Square, t ∈ Icc (0:ℝ) 10 →
      Tendsto (fun n => F n t) atTop (𝓝 y) := by
    by_cases h : t ∈ Icc (0:ℝ) 10
    · have c : CauchySeq (fun n => F n t) := by
        refine Metric.cauchySeq_iff.mpr fun ε p => ?_
        obtain ⟨n,j⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds (half_pos p)))
        refine ⟨n,fun x a y b => (step x y t h).trans_lt ?_⟩
        exact (add_lt_add (j x a) (j y b)).trans_eq (add_halves ε)
      obtain ⟨y,z⟩ := cauchySeq_tendsto_of_complete c
      exact ⟨y,fun _ => z⟩
    exact ⟨0,fun x => False.elim (h x)⟩
  choose Y r using m
  have w (n : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) 10) :
      dist (F n t) (Y t) ≤ a n := by
    have e := le_of_tendsto_of_tendsto
      (tendsto_const_nhds.dist (r t h)) (l.const_add (a n))
      (Eventually.of_forall fun j => step n j t h)
    simpa only [add_zero] using e
  refine ⟨Y,?_,r,w⟩
  have u : TendstoUniformlyOn F Y atTop (Icc (0:ℝ) 10) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε p => ?_
    filter_upwards [l.eventually (gt_mem_nhds p)] with i hi t ht
    rw [dist_comm]
    exact (w i t ht).trans_lt hi
  exact u.continuousOn (Eventually.of_forall fun i => (cont i).continuousOn).frequently

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
