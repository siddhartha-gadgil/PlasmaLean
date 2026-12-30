/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCutBound

/-! # The scalar test for the magnetic transport derivative -/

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

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric
variable {X Q : ShellL2 D} {w : L2box D ℝ} {φ : Space → ℝ}

theorem curl_test {x : Space} (p : DifferentiableAt ℝ φ x) (e b : Space) :
    cross b (fieldCurl (fun y => φ y • e) x) =
      ⟪b,e⟫ • _root_.gradient φ x - (fderiv ℝ φ x b) • e := by
  have h : fderiv ℝ (fun y => φ y • e) x = (fderiv ℝ φ x).smulRight e :=
    (p.hasFDerivAt.smul_const e).fderiv
  rw [fieldCurl,h]
  ext i
  fin_cases i <;>
    simp [curlOp,cross,crossProduct,← inner_gradient_left,PiLp.inner_apply,
      Fin.sum_univ_three,coordVec] <;> ring

theorem green_test {x : Space} (p : DifferentiableAt ℝ φ x) (q : DifferentiableAt ℝ B x)
    (e X : Space) :
    ⟪X,_root_.gradient (fun y => φ y * ⟪B y,e⟫) x⟫ =
      ⟪X,cross (B x) (fieldCurl (fun y => φ y • e) x)⟫ +
        φ x * ⟪fderiv ℝ B x X,e⟫ + fderiv ℝ φ x (B x) * ⟪X,e⟫ := by
  have h := (p.hasFDerivAt.mul (q.hasFDerivAt.inner ℝ (hasFDerivAt_const e x))).fderiv
  erw [real_inner_comm _ X,inner_gradient_left,h,curl_test p,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (_root_.gradient φ x) X,inner_gradient_left]
  simp
  ring

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
