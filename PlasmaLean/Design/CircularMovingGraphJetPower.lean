/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetLaplacian

/-! # Normal powers in the Laplacian -/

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



variable {d f : Space → ℝ}

theorem grad_power (c : ContDiff ℝ 2 d) (k : ℕ) (x : Space) :
    gradient (d^(k+1)) x = (((k:ℝ)+1) * d x ^ k) • gradient d x := by
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    fderiv_pow _ (c.differentiable (by norm_num) x)]
  simp

theorem lap_power (c : ContDiff ℝ 2 d) (k : ℕ) (x : Space) :
    lap (d^(k+2)) x =
      d x ^ k * (((k:ℝ)+2)*(k+1)*⟪gradient d x,gradient d x⟫) +
      d x ^ (k+1) * ((k+2:ℝ)*lap d x) := by
  induction k with
  | zero =>
    rw [pow_two,lap_mul c c]
    norm_num
    ring
  | succ k ih =>
    rw [show d^(k+1+2) = d^(k+2)*d from pow_succ _ _,lap_mul (f := d^(k+2)) (c.pow _) c,
      grad_power c (k+1),ih,real_inner_smul_left,Pi.pow_apply]
    push_cast
    ring

theorem lap_power_mul (c : ContDiff ℝ 2 d) (a : ContDiff ℝ 2 f) (k : ℕ) (x : Space) :
    lap ((d^(k+2))*f) x =
      d x ^ k * (((k:ℝ)+2)*(k+1)*⟪gradient d x,gradient d x⟫*f x) +
      d x ^ (k+1) * (d x * lap f x + ((k:ℝ)+2) * lap d x * f x +
        2*((k:ℝ)+2)*⟪gradient d x,gradient f x⟫) := by
  rw [lap_mul (f := d^(k+2)) (c.pow _) a,lap_power c k,grad_power c (k+1),
    real_inner_smul_left,Pi.pow_apply]
  push_cast
  ring

end Persist.GraphJet
end PlasmaLean.Circular.Construction.Flow
