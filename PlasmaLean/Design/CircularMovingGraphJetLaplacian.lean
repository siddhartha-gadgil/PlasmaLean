/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetDefining

/-! # Laplacian product rules for compact boundary corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphJet

open Fields.QSRank
open Metric
open scoped ContDiff


open scoped RealInnerProductSpace



/-- Euclidean Laplacian in the Maxwell conventions. -/
def lap (f : Space → ℝ) : Space → ℝ := fieldDiv (gradient f)

variable {f g d : Space → ℝ} {n : WithTop ℕ∞}

theorem grad_reg (c : ContDiff ℝ (n+1) f) : ContDiff ℝ n (gradient f) :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (c.fderiv_right le_rfl)

theorem lap_reg (c : ContDiff ℝ (n+1+1) f) : ContDiff ℝ n (lap f) := by
  have h : ContDiff ℝ n (fderiv ℝ (gradient f)) := (grad_reg c).fderiv_right le_rfl
  unfold lap fieldDiv divOp
  fun_prop

private theorem grad_add (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) :
    gradient (f+g) = gradient f + gradient g := by
  funext x
  apply ext_inner_right ℝ
  intro y
  rw [Pi.add_apply,inner_add_left,inner_gradient_left,inner_gradient_left,inner_gradient_left,
    fderiv_add (a.differentiable (by norm_num) x) (b.differentiable (by norm_num) x)]
  rfl

private theorem grad_mul (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) :
    gradient (f*g) = f • gradient g + g • gradient f := by
  funext x
  apply ext_inner_right ℝ
  intro y
  change _ = ⟪f x • gradient g x + g x • gradient f x,y⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left,
    inner_gradient_left,inner_gradient_left,
    fderiv_mul (a.differentiable (by norm_num) x) (b.differentiable (by norm_num) x)]
  rfl

private theorem div_add {X Y : Space → Space} (a : ContDiff ℝ 1 X) (b : ContDiff ℝ 1 Y)
    (x : Space) : fieldDiv (X+Y) x = fieldDiv X x + fieldDiv Y x := by
  rw [fieldDiv,fderiv_add (a.differentiable one_ne_zero x) (b.differentiable one_ne_zero x)]
  simp [fieldDiv,divOp,Finset.sum_add_distrib]

private theorem grad_one (c : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
  grad_reg (by norm_num; exact c)

theorem lap_add (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) (x : Space) :
    lap (f+g) x = lap f x + lap g x := by
  rw [lap,grad_add a b,div_add (grad_one a) (grad_one b)]
  rfl

theorem lap_mul (a : ContDiff ℝ 2 f) (b : ContDiff ℝ 2 g) (x : Space) :
    lap (f*g) x = f x * lap g x + g x * lap f x + 2 * ⟪gradient f x,gradient g x⟫ := by
  have a1 : ContDiff ℝ 1 f := a.of_le (by norm_num)
  have b1 : ContDiff ℝ 1 g := b.of_le (by norm_num)
  rw [lap,grad_mul a b,div_add (a1.smul (grad_one b)) (b1.smul (grad_one a))]
  change fieldDiv (fun y => f y • gradient g y) x + fieldDiv (fun y => g y • gradient f y) x = _
  rw [fieldDiv_smul (a1.differentiable one_ne_zero x) ((grad_one b).differentiable one_ne_zero x),
    fieldDiv_smul (b1.differentiable one_ne_zero x) ((grad_one a).differentiable one_ne_zero x),
    QSRank.along,QSRank.along,← inner_gradient_left,← inner_gradient_left,
    real_inner_comm (gradient f x) (gradient g x)]
  unfold lap
  ring

theorem lap_square (c : ContDiff ℝ 2 d) (a : ContDiff ℝ 2 f) (x : Space) :
    lap ((d*d)*f) x =
      2 * ⟪gradient d x,gradient d x⟫ * f x +
      d x * (2 * lap d x * f x + 4 * ⟪gradient d x,gradient f x⟫) +
      d x ^ 2 * lap f x := by
  rw [lap_mul (f := d*d) (c.mul c) a,lap_mul c c,grad_mul c c]
  change d x * d x * lap f x + f x * _ +
    2 * ⟪d x • gradient d x + d x • gradient d x,gradient f x⟫ = _
  rw [inner_add_left,real_inner_smul_left]
  ring

theorem lap_cube (c : ContDiff ℝ 2 d) (a : ContDiff ℝ 2 g) (x : Space) :
    lap ((d*d)*(d*g)) x =
      6 * d x * ⟪gradient d x,gradient d x⟫ * g x +
      d x ^ 2 * (2 * lap d x * g x + 4 * ⟪gradient d x,gradient g x⟫ + lap (d*g) x) := by
  rw [lap_square (f := d*g) c (c.mul a),grad_mul c a]
  change _ + d x * (_ + 4 * ⟪gradient d x,d x • gradient g x + g x • gradient d x⟫) + _ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,Pi.mul_apply]
  ring

end Persist.GraphJet
end PlasmaLean.Circular.Construction.Flow
