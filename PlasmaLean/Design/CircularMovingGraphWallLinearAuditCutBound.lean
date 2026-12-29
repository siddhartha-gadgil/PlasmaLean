/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCut

/-! # A field derivative bound independent of the width of the removed strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric

theorem window_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖fderiv ℝ window t‖ * |t| ≤ C := by
  have v : ContDiff ℝ 1 window := window.contDiff
  have w := v.continuous_fderiv one_ne_zero
  have f : Continuous (fun t => ‖fderiv ℝ window t‖ * |t|) :=
    w.norm.mul continuous_id.abs
  have k : HasCompactSupport (fun t => ‖fderiv ℝ window t‖ * |t|) :=
    (window.hasCompactSupport.fderiv ℝ).norm.mul_right
  obtain ⟨C,h⟩ := f.bounded_above_of_compact_support k
  exact ⟨|C|,abs_nonneg _,fun t => (le_abs_self _).trans ((h t).trans (le_abs_self _))⟩

theorem cut_derivative_bound (c : Collar D B d) (s : WallPath.Side D B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ x ∈ interior D, ‖fderiv ℝ (cut D d n) x (B x)‖ ≤ K := by
  obtain ⟨C,p,h⟩ := window_bound
  obtain ⟨L,q,g⟩ := c.tangent s
  refine ⟨L*C,mul_nonneg q p,?_⟩
  intro n x hx
  have w : ContDiff ℝ 1 window := window.contDiff
  have a := c.smooth.differentiable (by norm_num) x
  have b : DifferentiableAt ℝ (fun y => (n:ℝ)*d y) x := a.const_mul _
  rw [(cut_inside hx d n).fderiv_eq,fderiv_const_sub]
  erw [fderiv_comp _ (w.differentiable one_ne_zero _) b,
    fderiv_const_mul a]
  change ‖- (fderiv ℝ window ((n:ℝ)*d x) ((n:ℝ) • fderiv ℝ d x (B x)))‖ ≤ L * C
  rw [norm_neg]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h ((n:ℝ)*d x)) q)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (g x (subset_closure (interior_subset hx))) (abs_nonneg _)) (norm_nonneg _))
  rw [abs_mul]
  exact le_of_eq (by ring)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
