/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFinitePairing

/-! # A uniform bound on the cubic remainder for unrestricted flux changes -/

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

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

/-- Local estimates involving only the geometry, the pressure, the
original field and the motion. No smallness criterion on U or n enters. -/
structure Bounds (V B : Space → Space) (p h K : ℝ) (x : Space) : Prop where
  grad : ‖fderiv ℝ V x‖ ≤ h
  adv : ‖fderiv ℝ B x (V x)‖ ≤ K*h
  frozen : ‖GraphMetric.frozen V B x‖ ≤ K*h
  jac : |pathJac V 1 x-1| ≤ K*h
  quad : ‖(pathJac V 1 x-1-fieldDiv V x) • B x‖ ≤ K*h^2
  cube : |2*total B p x * (fderiv ℝ V x).det| ≤ K*h^3

def cubic (K : ℝ) := 8*(2+K)*K^2+K

theorem cubic_nonneg (k : 0 ≤ K) : 0 ≤ cubic K := by unfold cubic; positivity

private theorem loss {T R : Space} {b c e : ℝ} (p : 0 ≤ h) (k : 0 ≤ K)
    (t : ‖T‖ ≤ e + 2*K*h) (r : ‖R‖ ≤ h*(e + 2*K*h))
    (j : |b| ≤ K*h) (d : |c| ≤ K*h^3) :
    -(2*(2+K)*h * e^2 + cubic K * h^3) ≤ 2*⟪T,R⟫ - b*‖T‖^2 - c := by
  let L := e + 2*K*h
  have a : 0 ≤ L := (norm_nonneg _).trans t
  have y : -⟪T,R⟫ ≤ L*(h*L) := (neg_le_abs _).trans
    ((abs_real_inner_le_norm T R).trans (mul_le_mul t r (norm_nonneg R) a))
  have m : b*‖T‖^2 ≤ K*h*L^2 :=
    mul_le_mul ((le_abs_self _).trans j) (pow_le_pow_left₀ (norm_nonneg _) t 2)
      (sq_nonneg _) (mul_nonneg k p)
  have q : L^2 ≤ 2*e^2 + 8*K^2*h^2 := by
    unfold L
    nlinarith only [sq_nonneg (e - 2*K*h)]
  refine le_trans (b := -((2+K)*h*L^2 + K*h^3)) ?_ ?_
  · unfold cubic
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (2+K)*h by positivity)]
  linarith only [y,m,(le_abs_self _).trans d]

theorem Bounds.error_bound (b : Bounds V B p h K x) (U : Space → Space)
    (ph : 0 ≤ h) (pk : 0 ≤ K) (db : DifferentiableAt ℝ B x)
    (dv : DifferentiableAt ℝ V x) (div : fieldDiv B x = 0) :
    -(2*(2+K)*h*‖response V B U x‖^2 + cubic K*h^3) ≤ error V B U p x := by
  have u : ‖U x‖ ≤ ‖response V B U x‖ + K*h := by
    have t := norm_sub_le (response V B U x) (GraphMetric.frozen V B x)
    rw [show response V B U x - GraphMetric.frozen V B x = U x from add_sub_cancel_right ..] at t
    exact t.trans (add_le_add le_rfl b.frozen)
  refine loss ph pk ?_ ?_ b.jac b.cube
  · rw [shift,transport_eq dv db div,← add_assoc]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl b.adv).trans ?_)
    change ‖response V B U x‖ + K*h ≤ _
    linarith [mul_nonneg pk ph]
  have y := ((fderiv ℝ V x).le_of_opNorm_le b.grad (U x)).trans
    (mul_le_mul_of_nonneg_left u ph)
  exact (norm_sub_le _ _).trans ((add_le_add y b.quad).trans (le_of_eq (by ring)))

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
