/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthStrip
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthDerivative

/-! # Explicit dependence of both spatial tests on the buffer width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


def derivativeCost (r : ℝ) := max (kernel₁/r) (kernel₂/r^2)

theorem derivativeCost_nonneg (p : 0 < r) : 0 ≤ derivativeCost r :=
  (div_nonneg kernel₁_nonneg p.le).trans (le_max_left _ _)

theorem scale_grad (k : IsCompact K) (p : 0 < r) (w : ℝ) (x : Space) :
    ‖fderiv ℝ (barrierAt K r w) x‖ ≤ kernel₁/r := by
  unfold barrierAt
  rw [fderiv_const_sub,norm_neg]
  exact (average_first (Mollifier.smooth r) (Mollifier.compact p)
    (O:=thickening w K) k.isBounded.thickening x).trans_eq (first_norm p)

theorem scale_hess (k : IsCompact K) (p : 0 < r) (w : ℝ) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (barrierAt K r w)) x‖ ≤ kernel₂/r^2 := by
  let g := Mollifier.fraction r (thickening w K)
  have e : fderiv ℝ (barrierAt K r w) = -fderiv ℝ g := funext fun _ => fderiv_const_sub _
  rw [e,fderiv_neg]
  refine (norm_neg (fderiv ℝ (fderiv ℝ g) x)).trans_le ?_
  exact (average_second (Mollifier.smooth r) (Mollifier.compact p)
    (O:=thickening w K) k.isBounded.thickening x).trans_eq (second_norm p)

theorem barrierAt_spec (k : IsCompact K) (p : 0 < r) {w : ℝ} (j : r < w) :
    Barrier K (barrierAt K r w) (derivativeCost r) := by
  refine ⟨contDiff_const.sub (smooth_fraction k.isBounded.thickening p),?_,?_,
    fun x => (scale_grad k p w x).trans (le_max_left _ _),
    fun x => (scale_hess k p w x).trans (le_max_right _ _),barrierAt_flat k p w⟩
  · intro x
    have b := Mollifier.range p (thickening w K) x
    exact ⟨sub_nonneg.mpr b.2,sub_le_self _ b.1⟩
  intro x h
  exact barrierAt_zero p (mem_thickening_iff.mpr ⟨x,h,(dist_self _).trans_lt (sub_pos.mpr j)⟩)

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
