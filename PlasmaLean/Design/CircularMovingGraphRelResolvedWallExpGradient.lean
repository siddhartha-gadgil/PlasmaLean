/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDampGate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareContact

/-! # Exponential barrier with relative gradient and curvature control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {d l : ℝ} {S : Set Space}


def rising (l : ℝ) (χ : Space → ℝ) (x : Space) : ℝ := Real.exp (l * χ x)

theorem rising_pos (l : ℝ) (χ : Space → ℝ) (x : Space) : 0 < rising l χ x :=
  Real.exp_pos _

theorem rising_smooth (s : ContDiff ℝ ∞ χ) (l : ℝ) : ContDiff ℝ ∞ (rising l χ) :=
  (contDiff_const.mul s).exp

theorem rising_deriv (s : ContDiff ℝ ∞ χ) (l : ℝ) :
    fderiv ℝ (rising l χ) = fun x => (l * rising l χ x) • fderiv ℝ χ x := by
  funext x
  have j := s.differentiable (by simp) x
  unfold rising
  rw [fderiv_exp (j.const_mul l), fderiv_const_mul j, smul_smul, mul_comm]

theorem rising_grad (s : ContDiff ℝ ∞ χ) (g : Localized χ S d)
    (hl : 0 ≤ l) (x : Space) :
    ‖fderiv ℝ (rising l χ) x‖ ≤ (l * rising l χ x) * (firstPrice / d) := by
  have h := mul_nonneg hl (rising_pos l χ x).le
  rw [rising_deriv s, norm_smul, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (g.grad _) h

theorem rising_hessian (s : ContDiff ℝ ∞ χ) (l : ℝ) (x : Space) :
    fderiv ℝ (fderiv ℝ (rising l χ)) x =
      (l * rising l χ x) • fderiv ℝ (fderiv ℝ χ) x +
      (l • fderiv ℝ (rising l χ) x).smulRight (fderiv ℝ χ x) := by
  have h := (rising_smooth s l).differentiable (by simp) x
  have k : ContDiff ℝ 1 (fderiv ℝ χ) := s.fderiv_right (by simp)
  rw [rising_deriv s l, fderiv_fun_smul (h.const_mul l) (k.differentiable one_ne_zero x),
    fderiv_const_mul h, rising_deriv s]

theorem rising_second (s : ContDiff ℝ ∞ χ) (g : Localized χ S d)
    (hl : 1 ≤ l) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (rising l χ)) x‖ ≤
      (l * rising l χ x) * (secondPrice / d ^ 2 + l * (firstPrice / d) ^ 2) := by
  have p := zero_le_one.trans hl
  have b := rising_pos l χ x
  have j := rising_grad s g p x
  let r := fderiv ℝ (rising l χ) x
  have v : ‖(l • r).smulRight (fderiv ℝ χ x)‖ ≤ ‖l • r‖ * ‖fderiv ℝ χ x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((l • r).le_opNorm w) (norm_nonneg _)
  rw [rising_hessian s]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl v).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg p, Real.norm_of_nonneg (mul_nonneg p b.le)]
  have h := mul_le_mul_of_nonneg_left j p
  refine (add_le_add (mul_le_mul (le_refl (l * rising l χ x))
    (g.hess x) (norm_nonneg _) (by positivity))
    (mul_le_mul h (g.grad x) (norm_nonneg _) ((mul_nonneg p (norm_nonneg _)).trans h))).trans_eq ?_
  ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
