/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceRealize
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteBurn

/-! # Uniform launch box for the smooth current densities -/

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

variable {τ β : ℝ} {v : Device τ β} {w L r R M : ℝ}
    {S : Space → Space →ₗ[ℝ] Space}
    {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- The thickened gas lies in a ball of radius linear in the dilation, with
a single coefficient for all widths smaller than the dilation. -/
theorem radius (v : Device τ β) : ∃ R > 0, ∀ {w L : ℝ}, 0 < L → w ≤ L →
    Mollifier.gas v w L ⊆ closedBall 0 (L*R) := by
  obtain ⟨B,p,b⟩ := v.v.dom.co.isBounded.subset_closedBall_lt 0 0
  refine ⟨1+B,by positivity,?_⟩
  intro w L l e x h
  obtain ⟨y,j,m⟩ := mem_thickening_iff.mp h
  have i : ‖L⁻¹ • y‖ ≤ B := mem_closedBall_zero_iff.mp (b (subset_closure j))
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr l.le),inv_mul_le_iff₀ l] at i
  apply mem_closedBall_zero_iff.mpr
  have a := norm_le_norm_sub_add x y
  rw [← dist_eq_norm] at a
  linarith only [e,m,a,i]

theorem launch_start {Ω : Set Space} {d : Data} (j : SpatialLaunch z q Rₘ C K Ω d)
    (m : C*K ≤ M) (inc : Ω ⊆ closedBall 0 R) :
    Start (charges q) M Rₘ R j.total := by
  have box : Box M j.total := by
    filter_upwards [j.law] with p h
    rw [h]
    exact ⟨(j.cap p).1,(j.cap p).2.trans m⟩
  refine ⟨box,?_,?_,?_,?_⟩
  · have i := L1.integrable_coeFn j.total
    rw [memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable]
    apply (i.norm.mul_const M).mono' (by fun_prop)
    filter_upwards [box] with p h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq,Real.norm_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 h.1
  · filter_upwards [j.law] with p e h
    rw [e]
    exact by_contra fun a => h (inc (j.support p a).1)
  · filter_upwards [j.law] with p e h
    rw [e]
    exact by_contra fun a => h (mem_closedBall_zero_iff.mpr (j.support p a).2)
  exact j.maxwell.mono fun _ h => h.1

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
