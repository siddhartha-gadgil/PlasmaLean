/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotionTrace

/-! # Advection and divergence commutators in the shifted smoothing -/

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

def divLoad (V : Space → Space) (t : ℝ) (X : ShellL2 D) (w : L2box D ℝ) (x y : Space) :=
  mask V t x y * w y - fderiv ℝ (kernel t) (x - point V t y) (t • fderiv ℝ V y (X y))

def speedLoad (V B : Space → Space) (t : ℝ) (X R : ShellL2 D) (x y : Space) :=
  mask V t x y • R y + fderiv ℝ (kernel t) (x - point V t y)
    (B x - (B y + t • fderiv ℝ V y (B y))) • X y

theorem div_identity (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (x : Space) (g : green D X w (mask V t x) = 0) :
    Integrable (divLoad V t X w x) (volume.restrict D) ∧
      fieldDiv (motion V t X) x = ∫ y in D, divLoad V t X w x y := by
  have c := smooth_mask r t x
  have i := test_int (mem cp (show Continuous (_root_.gradient (mask V t x)) from
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero))) X
  have j := test_int (mem cp c.continuous) w
  have k := trace.integrable_comp (derivand_int cp r p X x)
  have e : divLoad V t X w x = fun y =>
      trace (derivand V t X x y) +
        (⟪X y,_root_.gradient (mask V t x) y⟫ + ⟪w y,mask V t x y⟫) := by
    funext y
    rw [divLoad,derivand,trace_right,real_inner_comm _ (X y),inner_gradient_left,
      derivative_mask r,map_add,Real.inner_apply]
    ring
  rw [e]
  refine ⟨k.add (i.add j),?_⟩
  rw [integral_trace cp r p,integral_add k (by exact i.add j),integral_add i j]
  rw [green] at g
  rw [g,add_zero]

theorem speed_identity (s : WallPath.Side D B) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (x : Space) (h : (∫ y in D, advect B X R (mask V t x) y) = 0) :
    Integrable (speedLoad V B t X R x) (volume.restrict D) ∧
      fderiv ℝ (motion V t X) x (B x) = ∫ y in D, speedLoad V B t X R x y := by
  have i := advect_int s X R (smooth_mask r t x)
  have j := derivand_int s.cp r p X x
  have k := j.apply_continuousLinearMap (B x)
  have e : speedLoad V B t X R x = fun y =>
      derivand V t X x y (B x) + advect B X R (mask V t x) y := by
    funext y
    simp only [speedLoad,map_sub,sub_smul,derivand,advect,derivative_mask r,
      ContinuousLinearMap.smulRight_apply,neg_smul]
    abel
  rw [e]
  exact ⟨k.add i,by rw [(derivative s.cp r p X x).fderiv,ContinuousLinearMap.integral_apply j,
    integral_add k i,h,add_zero]⟩

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
