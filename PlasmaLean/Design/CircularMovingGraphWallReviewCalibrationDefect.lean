/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationQuadratic

/-! # Pointwise magnetic error with uniform quadratic remainder -/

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
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

variable {K R : ℝ} {x : Space}

namespace Bulk

def defect (V B X A : Space → Space) (x : Space) :=
  B x + X x + fderiv ℝ V x (B x + X x) - pathJac V 1 x • A (x+V x)

def price (K R : ℝ) := 2*K+K^2+2*R

theorem defect_bound (s : Side D B) (b : Bounds V B p h K x)
    (ph : 0 ≤ h) (pk : 0 ≤ K) (j : |pathJac V 1 x| ≤ 2)
    (hx : x ∈ D) (dv : DifferentiableAt ℝ V x) (X : Space → Space)
    (e : ‖A (x+V x) - B x - fderiv ℝ B x (V x)‖ ≤ R*h^2) :
    ‖defect V B X A x - response V B X x‖ ≤ h*(‖response V B X x‖ + price K R*h) := by
  obtain ⟨Ω,op,sub,c⟩ := s.ext
  have db := (c.contDiffAt (op.mem_nhds (sub (subset_closure hx)))).differentiableAt one_ne_zero
  have u : ‖X x‖ ≤ ‖response V B X x‖ + K*h := by
    have t := norm_sub_le (response V B X x) (frozen V B x)
    rw [show response V B X x - frozen V B x = X x from add_sub_cancel_right ..] at t
    exact t.trans (add_le_add le_rfl b.frozen)
  have r := ((fderiv ℝ V x).le_of_opNorm_le b.grad (X x)).trans
    (mul_le_mul_of_nonneg_left u ph)
  let J := pathJac V 1 x
  have a : ‖(J-1) • fderiv ℝ B x (V x)‖ ≤ K*h*(K*h) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul b.jac b.adv (norm_nonneg _) (mul_nonneg pk ph)
  have t : ‖J • (A (x+V x) - B x - fderiv ℝ B x (V x))‖ ≤ 2*(R*h^2) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul j e (norm_nonneg _) (by norm_num)
  rw [show defect V B X A x - response V B X x =
      fderiv ℝ V x (X x) - (J-1-fieldDiv V x) • B x - (J-1) • fderiv ℝ B x (V x) -
        J • (A (x+V x) - B x - fderiv ℝ B x (V x)) by
    have g := transport_eq dv db (s.div x hx)
    rw [defect,response,Pi.add_apply,eq_sub_of_add_eq g.symm,transport,map_add]
    simp only [J,sub_smul,smul_sub,one_smul]
    abel]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add r b.quad)) a)) t).trans_eq ?_)
  unfold price
  ring

end Bulk

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
