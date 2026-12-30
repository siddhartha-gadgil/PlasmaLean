/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneDerivative

/-! # Continuity of the derivative at zero gas fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}


theorem chain_zero (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (f : κ x = 0) (c : 0 < C)
    (b : ∀ᶠ z in 𝓝 x, ‖A z‖ ≤ C * κ z)
    (l : Tendsto (fun t => t * deriv H t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z => (deriv H (κ z) • fderiv ℝ κ z).smulRight (A z)) (𝓝 x) (𝓝 0) := by
  have q : IsLocalMin κ x := by
    filter_upwards with y
    exact f.le.trans (n y)
  have m := k.contDiffAt (x:=x) |>.continuousAt_fderiv one_ne_zero |>.tendsto
  rw [q.fderiv_eq_zero] at m
  have g := m.norm.mul_const C
  rw [norm_zero,zero_mul] at g
  obtain ⟨r,p,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp l 1 one_pos)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ g)
  filter_upwards [b,k.continuous.continuousAt.eventually
    (gt_mem_nhds (f.trans_lt (show 0 < r from p)))] with y u v
  have d : κ y * ‖deriv H (κ y)‖ ≤ 1 := by
    rcases (n y).eq_or_lt with t|t
    · rw [← t,zero_mul]
      exact zero_le_one
    have e : dist (κ y * deriv H (κ y)) 0 < 1 := j ⟨t,v⟩
    rw [dist_zero_right,norm_mul,Real.norm_of_nonneg t.le] at e
    exact e.le
  rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul]
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left d (mul_nonneg (norm_nonneg (fderiv ℝ κ y)) c.le)
    using 1 <;> ring

theorem continuous_jet (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (a : ContDiff ℝ 1 A) (f : κ x = 0) (c : 0 < C) (d : κ x < η)
    (b : ∀ᶠ z in 𝓝 x, ‖A z‖ ≤ C * κ z)
    (v : ContinuousOn H (Icc 0 η)) (s : ∀ t ∈ Ioc 0 η, ContDiffAt ℝ 1 H t)
    (l : Tendsto (fun t => t * deriv H t) (𝓝[>] 0) (𝓝 0)) :
    ContinuousAt (fderiv ℝ (fun z => H (κ z) • A z)) x := by
  have t := (comp_continuous k n d v).tendsto.smul
    (a.contDiffAt (x:=x) |>.continuousAt_fderiv one_ne_zero |>.tendsto)
  have g := t.add (chain_zero k n f c b l)
  rw [(flat k n f b).2.fderiv,smul_zero,zero_add] at g
  unfold ContinuousAt
  rw [(flat_weighted k n f b (comp_continuous k n d v)).fderiv]
  refine g.congr' ?_
  filter_upwards [eventually_eventually_nhds.mpr b,
    k.continuous.continuousAt.eventually (gt_mem_nhds d)] with y hy ey
  exact (derivative k n a ey hy v s).fderiv.symm

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
