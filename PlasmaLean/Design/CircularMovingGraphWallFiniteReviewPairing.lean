/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewPull

/-! # Continuity of the flux pairing at a boundary-fixing limiting map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {D : Set Space} {U : Space → Space} {F : ℝ × Space → Space}

/-- The moving test is bounded uniformly on the compact spacetime rectangle.
The vector field itself need only be in L². -/
theorem pairing_limit (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (h : MemLp U 2 (volume.restrict D))
    (c : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ closure D)) :
    Tendsto (fun t => ∫ x in D, ⟪U x,F (t,x)⟫) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in D, ⟪U x,F (0,x)⟫)) := by
  obtain ⟨M,b⟩ := (isCompact_Icc.prod cp).exists_bound_of_continuousOn c
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt cp.measure_lt_top).ne
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖U x‖ * M) ?_ ?_
    ((h.integrable (by norm_num)).norm.mul_const M) ?_
  · filter_upwards [Icc_mem_nhdsGT one_pos] with t ht
    have g : ContinuousOn (fun x => F (t,x)) D :=
      c.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,subset_closure hx⟩)
    exact h.aestronglyMeasurable.inner (g.aestronglyMeasurable md)
  · filter_upwards [Icc_mem_nhdsGT one_pos] with t ht
    filter_upwards [ae_restrict_mem md] with x hx
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (b (t,x) ⟨ht,subset_closure hx⟩) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem md] with x hx
    have p : Tendsto (fun t : ℝ => (t,x)) (𝓝[>] (0:ℝ))
        (𝓝[Icc (0:ℝ) 1 ×ˢ closure D] (0,x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      filter_upwards [Icc_mem_nhdsGT one_pos] with t ht
      exact ⟨ht,subset_closure hx⟩
    exact tendsto_const_nhds.inner
      ((c (0,x) ⟨left_mem_Icc.mpr zero_le_one,subset_closure hx⟩).tendsto.comp p)

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
