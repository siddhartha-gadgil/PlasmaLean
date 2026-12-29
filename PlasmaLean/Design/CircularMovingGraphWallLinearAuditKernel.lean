/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTransport

/-! # A normalized ambient smoothing kernel -/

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

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric

def bump : ContDiffBump (0 : Space) := ⟨1/2,1,by norm_num,by norm_num⟩

def η : Space → ℝ := bump.normed volume

def scale (t : ℝ) := (t^Module.finrank ℝ Space)⁻¹

theorem scale_pos (p : 0 < t) : 0 < scale t := by
  unfold scale
  positivity

def kernel (t : ℝ) (x : Space) := scale t * η (t⁻¹ • x)

theorem smooth : ContDiff ℝ 1 η := bump.contDiff_normed

theorem smooth_kernel (t : ℝ) : ContDiff ℝ 1 (kernel t) :=
  contDiff_const.mul (smooth.comp (show ContDiff ℝ 1 (fun x : Space => t⁻¹ • x) by fun_prop))

theorem nonneg (p : 0 < t) (x : Space) : 0 ≤ kernel t x :=
  mul_nonneg (scale_pos p).le
    (div_nonneg bump.nonneg (integral_nonneg (fun _ => bump.nonneg)))

theorem normalized (p : 0 < t) :
    (∫ x, kernel t x) = 1 := by
  unfold kernel
  rw [integral_const_mul,Measure.integral_comp_inv_smul,abs_of_pos (pow_pos p _),
    show (∫ x, η x) = 1 from bump.integral_normed,smul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ p.ne')

theorem total (p : 0 < t) (a : Space) :
    (∫ x, kernel t (x - a)) = 1 :=
  (integral_sub_right_eq_self _ _).trans (normalized p)

theorem far (p : 0 < t) {x : Space} (h : t < ‖x‖) :
    kernel t =ᶠ[𝓝 x] (0 : Space → ℝ) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have e : bump.rOut ≤ dist (t⁻¹ • y) 0 := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p]
    exact (le_inv_mul_iff₀ p).mpr (by change t * 1 ≤ ‖y‖; rw [mul_one]; exact hy.le)
  simp [kernel,η,ContDiffBump.normed,bump.zero_of_le_dist e]

theorem support (p : 0 < t) : tsupport (kernel t) ⊆ closedBall 0 t :=
  fun _ h => mem_closedBall_zero_iff.mpr (le_of_not_gt fun a =>
    notMem_tsupport_iff_eventuallyEq.mpr (far p a) h)

theorem estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x,
      ‖kernel t x‖ ≤ scale t * C ∧ ‖fderiv ℝ (kernel t) x‖ * t ≤ scale t * C := by
  have k : HasCompactSupport η := bump.hasCompactSupport_normed
  obtain ⟨A,a⟩ := smooth.continuous.bounded_above_of_compact_support k
  obtain ⟨L,l⟩ := (smooth.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (k.fderiv ℝ).norm
  refine ⟨|A|+|L|,by positivity,?_⟩
  intro t p x
  have b := scale_pos p
  constructor
  · rw [kernel,norm_mul,Real.norm_eq_abs,abs_of_pos b]
    apply mul_le_mul_of_nonneg_left _ b.le
    exact (a _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have r := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul t⁻¹
  have e := (((smooth.differentiable one_ne_zero _).hasFDerivAt.comp x r).const_mul (scale t)).fderiv
  unfold kernel
  erw [e,norm_smul,Real.norm_eq_abs,abs_of_pos b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ b.le
  apply (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) p.le).trans
  rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,abs_inv,abs_of_pos p,
    mul_one,mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  exact (le_abs_self _).trans ((l _).trans ((le_abs_self _).trans
    (le_add_of_nonneg_left (abs_nonneg _))))

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
