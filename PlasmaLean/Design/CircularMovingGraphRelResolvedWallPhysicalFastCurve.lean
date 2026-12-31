/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFixed

/-! # Continuous comparison paths in the phase Hilbert space -/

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

variable {χ : Weight} {a : ℝ} {u v : Square} {U V : Phase → ℝ}

theorem dist_of_bound (m : ⇑u =ᵐ[ν] U) (n : ⇑v =ᵐ[ν] V)
    (h : Bound (U-V) a) : dist u v ≤ a := by
  rw [dist_eq_norm,Lp.norm_def]
  exact (h.congr ((Lp.coeFn_sub u v).trans (m.sub n)).symm).le

theorem bound_of_dist (m : ⇑u =ᵐ[ν] U) (n : ⇑v =ᵐ[ν] V)
    (h : dist u v ≤ a) : Bound (U-V) a := by
  rw [dist_eq_norm,Lp.norm_def] at h
  exact (show Bound (⇑(u-v)) a from ⟨Lp.memLp _,h⟩).congr
    ((Lp.coeFn_sub u v).trans (m.sub n))

def curve (d : Test χ) (t : ℝ) : Square := (eval_mem d t).toLp _

theorem curve_ae (d : Test χ) (t : ℝ) : ⇑(curve d t) =ᵐ[ν] eval χ t :=
  (eval_mem d t).coeFn_toLp

theorem curve_cont (d : Test χ) : Continuous (curve d) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [eval_near d t (half_pos p)] with s z
  exact (dist_of_bound (curve_ae d s) (curve_ae d t) z).trans_lt (half_lt_self p)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
