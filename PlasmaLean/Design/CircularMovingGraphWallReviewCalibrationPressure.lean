/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationNested

/-! # The pressure coefficient is precisely the inward magnetic curvature form -/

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

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

variable {D E : Set Space} {A B Y Z : Space → Space}

theorem regular_pressure (c : ContDiff ℝ 2 A) (p : ℝ) : ContDiff ℝ 2 (pressure A p) :=
  (c.norm_sq ℝ).add contDiff_const

theorem slope_jump (a : Extension D B A) (d : Extension E Z Y)
    (u : Side D B) (v : Side E Z)
    (m : x ∈ closure D) (n : x ∈ closure E) (p q : ℝ) (w : Space) :
    fderiv ℝ (pressure Y q - pressure A p) x (-w) =
      2 * fderiv ℝ (pressureDifference B Z) x w := by
  obtain ⟨_,o,i,c⟩ := u.ext
  obtain ⟨_,k,j,t⟩ := v.ext
  have b := ((c.contDiffAt (o.mem_nhds (i m))).differentiableAt one_ne_zero).hasFDerivAt
  have z := ((t.contDiffAt (k.mem_nhds (j n))).differentiableAt one_ne_zero).hasFDerivAt
  have r := (((d.smooth.differentiable (by norm_num) x).hasFDerivAt.norm_sq).add_const
    (2*q)).sub (((a.smooth.differentiable (by norm_num) x).hasFDerivAt.norm_sq).add_const
      (2*p))
  have h := (b.norm_sq.const_mul (1/2)).sub (z.norm_sq.const_mul (1/2))
  have e : pressureDifference B Z =
      (fun y => 1/2 * ‖B y‖^2) - (fun y => 1/2 * ‖Z y‖^2) := by
    funext y
    simp only [pressureDifference,Pi.sub_apply]
    ring
  unfold pressure
  rw [r.fderiv,e,h.fderiv,d.same n,d.jet n,a.same m,a.jet m]
  simp
  ring

theorem factor_jump (a : Extension D B A) (d : Extension E Z Y)
    (u : Side D B) (v : Side E Z)
    (m : movedPoint Ψ i p ∈ closure D) (n : movedPoint Ψ i p ∈ closure E) (s t : ℝ) :
    factor Ψ i (pressure Y t - pressure A s) p =
      normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z p := by
  rw [factor,outward,slope_jump a d u v m n,normalJump]
  ring

theorem scale_jump {a b : Space} {l p q : ℝ}
    (h : 0 < l) (e : ‖b‖^2-‖a‖^2 = 2*((p-q)/l^2)) :
    ‖l • b‖^2 + 2*q - (‖l • a‖^2 + 2*p) = 0 := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos h]
  have d := (eq_div_iff (pow_ne_zero 2 h.ne')).mp
    (show ‖b‖^2-‖a‖^2 = (2*(p-q))/l^2 by rw [e,mul_div_assoc])
  linarith only [d]

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
