/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayRoot
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardVolume
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardCollar
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceReady

/-! # Cutoffs and the volume bound for forces on a moving layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {O K W U V : Set Space} {b : Surface O} {r M : ℝ}
  {f : Space → Space} {ψ φ χ : Space → ℝ}


theorem load (h : Estimates b r M f) : Load f := ⟨h.smooth,h.compact⟩

/-- Multiplying by a fixed cutoff preserves all relative estimates.
Only its derivative on the fixed compact set enters the new bound. -/
theorem local_cut (b : Surface O) (c : IsCompact K) (d : ContDiff ℝ ∞ χ)
    (z : Set.range χ ⊆ Icc (0:ℝ) 1) (m : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ f : Space → Space,
      Estimates b r M f → tsupport f ⊆ K →
      Estimates b r L (fun y => χ y • f y) := by
  obtain ⟨D,q⟩ := c.exists_bound_of_continuousOn
    (d.continuous_fderiv (by simp)).continuousOn
  let B := max 0 D
  have p : 0 ≤ B := le_max_left _ _
  have l : M ≤ M + B*(M*(M+1)) := le_add_of_nonneg_right (by positivity)
  have v (x : Space) : ‖χ x‖ ≤ 1 := by
    have t := z (mem_range_self x)
    rw [Real.norm_of_nonneg t.1]
    exact t.2
  refine ⟨_,m.trans_le l,?_⟩
  intro r hr f h s
  have g := (load h).mul d
  refine ⟨g.smooth,g.compact,fun x hx => by rw [h.off x hx,smul_zero],?_,
    fun x => (h.area x).trans (div_le_div_of_nonneg_right l hr.1.le),?_⟩
  · intro x
    have t := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.relative x)) m
    rw [norm_smul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (v x)).trans (h.relative x)).trans
      (mul_le_mul_of_nonneg_right l t)
  intro x
  rw [fderiv_fun_smul (d.differentiable (by simp) x) (h.smooth.differentiable (by simp) x),
    add_div]
  apply (norm_add_le _ _).trans
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (v x)).trans (h.derivative x)) ?_
  apply (le_div_iff₀ hr.1).mpr
  refine (mul_le_of_le_one_right (by positivity) hr.2).trans ?_
  by_cases j : x ∈ K
  · exact mul_le_mul ((q x j).trans (le_max_right _ _))
      (h.uniform hr.1 m x) (norm_nonneg _) p
  · have a : x ∉ tsupport f := fun h => j (s h)
    rw [image_eq_zero_of_notMem_tsupport a,norm_zero,mul_zero]
    positivity

theorem compact_layer (b : Surface O) :
    IsCompact (frontier O) :=
  isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
