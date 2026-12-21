/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # Magnetic area as the curl of a pulled back primitive -/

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

variable {A : Plane → ℝ} {U : Plane → Plane} {q : Plane}

def coeff (A : Plane → ℝ) (U : Plane → Plane) (v q : Plane) :=
  A (U q) * (fderiv ℝ U q v).1

theorem coeff_smooth (a : ContDiffAt ℝ 1 A (U q)) (u : ContDiffAt ℝ 2 U q) (v : Plane) :
    ContDiffAt ℝ 1 (coeff A U v) q :=
  (a.comp q (u.of_le (by norm_num))).mul
    (((u.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).fst)

theorem coeff_diff (a : ContDiffAt ℝ 1 A (U q)) (u : ContDiffAt ℝ 2 U q) (v w : Plane) :
    fderiv ℝ (coeff A U v) q w =
      fderiv ℝ A (U q) (fderiv ℝ U q w) * (fderiv ℝ U q v).1 +
      A (U q) * (fderiv ℝ (fderiv ℝ U) q w v).1 := by
  have d := (a.differentiableAt one_ne_zero).hasFDerivAt.comp q
    (u.differentiableAt (by norm_num)).hasFDerivAt
  have e := ((u.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q
    (e.clm_apply (hasFDerivAt_const v q))
  have h := DFunLike.congr_fun (d.mul t).fderiv w
  change fderiv ℝ ((A ∘ U) * ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘
    (fun y => fderiv ℝ U y v))) q w = _
  rw [h]
  simp [mul_comm,add_comm]

theorem coeff_curl (a : ContDiffAt ℝ 1 A (U q)) (u : ContDiffAt ℝ 2 U q) :
    fderiv ℝ (coeff A U (1,0)) q (0,1) - fderiv ℝ (coeff A U (0,1)) q (1,0) =
      fderiv ℝ A (U q) (0,1) * (fderiv ℝ U q).det := by
  have lin (v : Plane) : fderiv ℝ A (U q) v =
      v.1 * fderiv ℝ A (U q) (1,0) + v.2 * fderiv ℝ A (U q) (0,1) := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    simp
  rw [coeff_diff a u,coeff_diff a u,(u.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0),
    lin (fderiv ℝ U q (0,1)),lin (fderiv ℝ U q (1,0)),plane_det_formula]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
