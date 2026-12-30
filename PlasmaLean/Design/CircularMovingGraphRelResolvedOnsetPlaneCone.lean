/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTransverse

/-! # Derivative cone of the radial mollifier against a supporting plane -/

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


theorem radial_slope (w : ℝ) (p : 0 < w) (x : Space) :
    ∃ a ≥ (0:ℝ), ∀ z, fderiv ℝ (Mollifier.density w) x z = -a * ⟪x,z⟫ := by
  have d := (hasFDerivAt_id (𝕜:=ℝ) x).norm_sq
  have h := ((d.const_mul (w^2)⁻¹).const_sub 1)
  simp only [id,inv_mul_eq_div,← div_pow] at h
  have c : Differentiable ℝ expNegInvGlue :=
    (expNegInvGlue.contDiff (n:=1)).differentiable (by norm_num)
  have u := (((c (Mollifier.height w x)).hasDerivAt.comp_hasFDerivAt x h).const_mul
    (Mollifier.factor/w^3)).fderiv
  let a := deriv expNegInvGlue (Mollifier.height w x)
  have n : 0 ≤ a := expNegInvGlue.monotone.deriv_nonneg
  have f := Mollifier.factor_pos
  refine ⟨Mollifier.factor/w^3 * a * (2/w^2),by positivity,?_⟩
  intro z
  apply (congrArg (fun f : Space →L[ℝ] ℝ => f z) u).trans
  simp [a,Mollifier.height]
  ring

theorem radial_cone (p : 0 < w) (b : w/2 ≤ ⟪x,e⟫) :
    ‖fderiv ℝ (Mollifier.density w) x‖ ≤ -2 * (fderiv ℝ (Mollifier.density w) x e) := by
  rcases le_total w ‖x‖ with n|n
  · have m : IsLocalMin (Mollifier.density w) x := by
      filter_upwards with y
      exact (Mollifier.zero p n).le.trans (Mollifier.nonneg p y)
    rw [m.fderiv_eq_zero]
    simp
  obtain ⟨a,l,h⟩ := radial_slope w p x
  rw [h]
  have d : 0 ≤ ⟪x,e⟫ := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by nlinarith)
  intro z
  rw [h,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg l]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x z) l).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (show ‖x‖ ≤ 2*⟪x,e⟫ by linarith only [n,b]) l]

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
