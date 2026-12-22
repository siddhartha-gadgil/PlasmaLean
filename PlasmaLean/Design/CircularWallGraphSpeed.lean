/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDifferenceBound
public import PlasmaLean.Design.CircularWallSlabContinuous

/-! # Uniform estimates for a graph displacement on the angular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def graphRate (h : Plane → ℝ → ℝ) (q : Plane) := deriv (h q) 0

theorem graph_speed {h : Plane → ℝ → ℝ} (ch : ContDiff ℝ 1 (Function.uncurry h))
    (zero : ∀ q, h q 0 = 0) {δ : ℝ} (pd : 0 < δ) :
    Continuous (graphRate h) ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℝ),
      ∀ q ∈ angularCell, |h q s| ≤ δ ∧ |h q s| ≤ C * |s| := by
  let g := fun p => fderiv ℝ (Function.uncurry h) p ((0,1) : Plane × ℝ)
  have cg : Continuous g := (ch.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have d (q : Plane) (s : ℝ) : HasDerivAt (h q) (g (q,s)) s :=
    (ch.differentiable one_ne_zero (q,s)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (q,t)) s ((hasDerivAt_const s q).prodMk (hasDerivAt_id' s))
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,bd⟩ := (cp.prod (isCompact_closedBall (0:ℝ) 1)).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨?_,C,?_⟩
  · have e : graphRate h = fun q => g (q,0) := funext fun q => (d q 0).deriv
    rw [e]
    exact cg.comp (continuous_id.prodMk continuous_const)
  have near : ∀ᶠ s in 𝓝 (0:ℝ), C*|s| < δ :=
    (continuous_const.mul continuous_id.abs).continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0:ℝ) one_pos)] with s hs sm
  intro q hq
  have lip := (convex_closedBall (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (d q t).differentiableAt)
    (fun t ht => by rw [(d q t).deriv]; exact bd (q,t) ⟨hq,ht⟩)
    (mem_closedBall_self zero_le_one) sm
  simp only [zero,sub_zero,Real.norm_eq_abs] at lip
  exact ⟨lip.trans hs.le,lip⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
