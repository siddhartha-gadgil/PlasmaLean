/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotion

/-! # Derivative of the inward smoothing operator -/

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

theorem local_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cp : IsCompact (closure D)) (X : L2box D E) :
    Integrable (fun y => X y) (volume.restrict D) := by
  simpa using scale_int (mem cp (continuous_const (y:=(1:ℝ)))) X

def derivand (V : Space → Space) (t : ℝ) (X : ShellL2 D) (x y : Space) :=
  (fderiv ℝ (kernel t) (x - point V t y)).smulRight (X y)

theorem derivand_meas (r : ContDiff ℝ 1 V) (t : ℝ) (X : ShellL2 D) (x : Space) :
    AEStronglyMeasurable (derivand V t X x) (volume.restrict D) :=
  (StrongDual.smulRightL ℝ Space Space).continuous₂.comp_aestronglyMeasurable₂
    (((smooth_kernel t).continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (smooth_point r t).continuous)).aestronglyMeasurable
    (Lp.memLp X).aestronglyMeasurable

theorem derivand_bound (cp : IsCompact (closure D)) (p : 0 < t) (X : ShellL2 D) (V : Space → Space) :
    ∃ g : Space → ℝ, Integrable g (volume.restrict D) ∧
      ∀ x y, ‖derivand V t X x y‖ ≤ g y := by
  obtain ⟨C,_,a⟩ := estimate
  refine ⟨_,(local_int cp X).norm.const_mul (scale t * C / t),?_⟩
  intro x y
  rw [derivand,ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ p).mpr (a t p _).2) (norm_nonneg _)

theorem derivand_int (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) (x : Space) :
    Integrable (derivand V t X x) (volume.restrict D) := by
  obtain ⟨_,h,b⟩ := derivand_bound cp p X V
  exact h.mono' (derivand_meas r t X x) (Eventually.of_forall (b x))

theorem derivative (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) (x : Space) :
    HasFDerivAt (motion V t X) (∫ y in D, derivand V t X x y) x := by
  obtain ⟨_,h,b⟩ := derivand_bound cp p X V
  have a (x : Space) := scale_int (mem cp (smooth_mask r t x).continuous) X
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x y => mask V t x y • X y) (F':=derivand V t X) univ_mem
    (Eventually.of_forall fun x => (a x).aestronglyMeasurable) (a x)
    (derivand_meas r t X x) (Eventually.of_forall fun y z _ => b z y) h ?_
  filter_upwards with y
  intro z _
  have j := (hasFDerivAt_id (𝕜:=ℝ) z).sub_const (point V t y)
  exact (((smooth_kernel t).differentiable one_ne_zero _).hasFDerivAt.comp z j).smul_const (X y)

theorem motion_smooth (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) :
    ContDiff ℝ 1 (motion V t X) := by
  obtain ⟨_,h,b⟩ := derivand_bound cp p X V
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (derivative cp r p X x).differentiableAt,?_⟩
  rw [show fderiv ℝ (motion V t X) = _ from funext fun x => (derivative cp r p X x).fderiv]
  refine continuous_of_dominated (derivand_meas r t X)
    (fun x => Eventually.of_forall (b x)) h ?_
  filter_upwards with y
  exact (StrongDual.smulRightL ℝ Space Space).continuous₂.comp₂
    (((smooth_kernel t).continuous_fderiv one_ne_zero).comp
      (continuous_id.sub continuous_const)) continuous_const

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
