/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationDefect

/-! # The exact discrepancy pulled back to the fixed cell -/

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


theorem regular (w : Chart W V Φ) : ContDiff ℝ 2 V := by
  rw [show V = ⇑Φ - id by funext x; simp [w.chart] ]
  exact w.smooth.sub contDiff_id

namespace Bulk

def costAt (V B X A : Space → Space) (x : Space) :=
  ‖defect V B X A x‖^2 / pathJac V 1 x

theorem pull (w : Chart W V Φ) (B X A : Space → Space) (x : Space) :
    |(fderiv ℝ Φ x).det| • ‖(pushField Φ (B+X) - A) (Φ x)‖^2 = costAt V B X A x := by
  have e : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ Space + fderiv ℝ V x := by
    rw [show ⇑Φ = id + V from funext w.chart,
      fderiv_add differentiableAt_id ((regular w).differentiable (by norm_num) x),fderiv_id]
  have j := w.pos x
  have z : (pushField Φ (B+X) - A) (Φ x) = (pathJac V 1 x)⁻¹ • defect V B X A x := by
    rw [Pi.sub_apply,pushField,Φ.symm_apply_apply,w.jac,abs_of_pos j,e,defect,smul_sub,
      inv_smul_smul₀ j.ne',w.chart]
    rfl
  rw [z,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr j),w.jac,abs_of_pos j,
    smul_eq_mul,costAt]
  field_simp

theorem cost_mem (w : Chart W V Φ) (s : Side D B) (a : Extension D B A)
    (x : NullFlux D X) :
    IntegrableOn (costAt V B X A) D ∧
      remainder D Φ B A X = ∫ z in D, costAt V B X A z := by
  have d (z : Space) (_ : z ∈ D) : HasFDerivWithinAt Φ (fderiv ℝ Φ z) D z :=
    (w.smooth.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt
  let f := fun y => ‖(pushField Φ (B+X) - A) y‖^2
  have m := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume s.md d Φ.injective.injOn f).mp (square_int ((push_square w s x).sub (a.mem s Φ)))
  have l := integral_image_eq_integral_abs_det_fderiv_smul volume s.md d Φ.injective.injOn f
  simp only [f,pull w] at m l
  exact ⟨m,l⟩

end Bulk

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
