/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftCharts

/-! # Local first-derivative bounds on the normal lift -/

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
namespace FiniteLift


theorem product_cost {φ : Space → ℝ} {Z : Space → Space} {x : Space}
    (c : DifferentiableAt ℝ φ x) (d : DifferentiableAt ℝ Z x) :
    ‖(φ • Z) x‖ + ‖fderiv ℝ (φ • Z) x‖ ≤
      (‖φ x‖ + ‖fderiv ℝ φ x‖) * (‖Z x‖ + ‖fderiv ℝ Z x‖) := by
  rw [show (φ • Z) x = φ x • Z x by rfl,norm_smul,fderiv_smul c d]
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [mul_nonneg (norm_nonneg (fderiv ℝ φ x)) (norm_nonneg (fderiv ℝ Z x))]

private theorem pull_cost {f : Label} (u : Regular f) {A : Space → Plane} {x : Space}
    (da : DifferentiableAt ℝ A x) :
    ‖(f ∘ A) x‖ + ‖fderiv ℝ (f ∘ A) x‖ ≤ (1 + ‖fderiv ℝ A x‖) * size 1 f := by
  have df := (u.smooth.differentiable (by norm_num)) (A x)
  rw [Function.comp_apply,fderiv_comp x df da]
  calc
    _ ≤ size 1 f + size 1 f * ‖fderiv ℝ A x‖ := add_le_add (u.value _)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (u.derivative _) (norm_nonneg _)))
    _ = _ := by ring

def bounded (Z : ScalarModes → Space → Space) (B : ℝ) : Set Space :=
  {x | ∀ ξ, Regular (synthesis 6 ξ) →
    ‖Z ξ x‖ + ‖fderiv ℝ (Z ξ) x‖ ≤ B * size 1 (synthesis 6 ξ)}

theorem local_bound {Z : ScalarModes → Space → Space} {y : Space}
    {A : Space → Plane} {N : Space → Space} (ca : ContDiffAt ℝ 2 A y)
    (cn : ContDiffAt ℝ 2 N y)
    (eqn : ∀ᶠ z in 𝓝 y, ∀ ξ, Z ξ z = synthesis 6 ξ (A z) • N z) :
    ∃ B : ℝ, y ∈ interior (bounded Z B) := by
  let cost := fun z => (1 + ‖fderiv ℝ A z‖) * (‖N z‖ + ‖fderiv ℝ N z‖)
  have c : ContinuousAt cost y :=
    (continuousAt_const.add (ca.continuousAt_fderiv (by norm_num)).norm).mul
      (cn.continuousAt.norm.add (cn.continuousAt_fderiv (by norm_num)).norm)
  refine ⟨cost y + 1,mem_interior_iff_mem_nhds.mpr ?_⟩
  have ev : ∀ᶠ z in 𝓝 y, cost z < cost y + 1 :=
    c.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [eqn.eventually_nhds,ca.eventually (by norm_num),
    cn.eventually (by norm_num),ev] with z e a n lt ξ u
  have link : Z ξ =ᶠ[𝓝 z] (synthesis 6 ξ ∘ A) • N := e.mono (fun _ h => h ξ)
  rw [link.eq_of_nhds,link.fderiv_eq]
  have da := a.differentiableAt (by norm_num)
  have df := (u.smooth.differentiable (by norm_num)) (A z)
  refine (product_cost (df.comp z da) (n.differentiableAt (by norm_num))).trans ?_
  refine (mul_le_mul_of_nonneg_right (pull_cost u da)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  exact (show _ = cost z * size 1 (synthesis 6 ξ) by unfold cost; ring).le.trans
    (mul_le_mul_of_nonneg_right lt.le (size_nonneg _ _))

end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
