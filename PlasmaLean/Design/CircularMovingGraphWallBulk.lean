/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVolume

/-! # Pressure and magnetic parts of the frozen path integrand -/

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
variable {B V : Space → Space} {x : Space}

/-- Total pressure with material pressure already multiplied by μ. -/
def total (B : Space → Space) (p : ℝ) (x : Space) := ⟪B x,B x⟫/2 + p

theorem total_smooth (cb : ContDiff ℝ 1 B) (p : ℝ) :
    ContDiff ℝ 1 (total B p) :=
  ((cb.inner ℝ cb).div_const 2).add contDiff_const

theorem total_rate (db : DifferentiableAt ℝ B x) (p : ℝ) (v : Space) :
    fderiv ℝ (total B p) x v = ⟪fderiv ℝ B x v,B x⟫ := by
  unfold total
  simp only [div_eq_inv_mul]
  rw [fderiv_add_const,fderiv_const_mul (db.inner ℝ db),smul_apply,smul_eq_mul,
    fderiv_inner_apply ℝ db db,real_inner_comm (B x)]
  ring

def stress (V B : Space → Space) (p : ℝ) (x : Space) :=
  ⟪B x,V x⟫ • B x - total B p x • V x

def first (V B : Space → Space) (p : ℝ) (x : Space) :=
  ⟪fderiv ℝ V x (B x),B x⟫ - total B p x * fieldDiv V x

theorem stress_smooth (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B) (p : ℝ) :
    ContDiff ℝ 1 (stress V B p) :=
  ((cb.inner ℝ cv).smul cb).sub ((total_smooth cb p).smul cv)

theorem stress_div (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B) (p : ℝ)
    (curl : fieldCurl B x = 0) (div : fieldDiv B x = 0) :
    fieldDiv (stress V B p) x = first V B p x := by
  have db := cb.differentiable one_ne_zero x
  have dv := cv.differentiable one_ne_zero x
  have dt := (total_smooth cb p).differentiable one_ne_zero x
  have a : DifferentiableAt ℝ (fun y => ⟪B y,V y⟫ • B y) x := (db.inner ℝ dv).smul db
  have b : DifferentiableAt ℝ (fun y => total B p y • V y) x := dt.smul dv
  change fieldDiv ((fun y => ⟪B y,V y⟫ • B y) - (fun y => total B p y • V y)) x = _
  rw [fieldDiv,fderiv_sub a b,divOp_sub,← fieldDiv,← fieldDiv,
    fieldDiv_smul (db.inner ℝ dv) db,fieldDiv_smul dt dv,div,QSRank.along,QSRank.along,
    fderiv_inner_apply ℝ db dv,total_rate db,inner_apply_symm_of_curlOp_eq_zero curl,
    real_inner_comm (fderiv ℝ V x (B x)) (B x),first]
  ring

def transport (V B : Space → Space) (x : Space) :=
  fderiv ℝ V x (B x) - fieldDiv V x • B x

theorem transport_eq (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (div : fieldDiv B x = 0) :
    transport V B x = frozen V B x + fderiv ℝ B x (V x) := by
  have eq : (fun y => cross (B y) (V y)) = -fun y => cross (V y) (B y) := by
    funext y
    ext k
    fin_cases k <;> simp [cross,crossProduct] <;> ring
  have h := transport_curl db dv div
  have neg : fieldCurl (fun y => cross (B y) (V y)) x = -frozen V B x := by
    rw [eq,fieldCurl,fderiv_neg,frozen,fieldCurl,Forms.curlOp_eq_curl,Forms.curlOp_eq_curl]
    exact map_neg curlCLM _
  rw [neg] at h
  rw [transport,← neg_eq_iff_eq_neg.mpr h]
  abel

/-- This flux is C¹ even for side fields that are only C¹ up to the
pressure face. The other term is paired with a gradient by Stokes. -/
def secondFlux (V B : Space → Space) (p : ℝ) (x : Space) :=
  cross (cross (V x) (B x)) (transpose V B x) + total B p x • volumeFlux V x

theorem second_smooth (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 1 B) (p : ℝ) :
    ContDiff ℝ 1 (secondFlux V B p) := by
  have a : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp (cv.of_le (by norm_num))).clm_apply cb
  exact ((crossBilinear.contDiff.comp a).clm_apply (transpose_smooth cv cb)).add
    ((total_smooth cb p).smul (volume_smooth cv))

def second (V B : Space → Space) (p : ℝ) (x : Space) :=
  ‖transport V B x‖^2 - total B p x * jacSecond V x

theorem second_div (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 1 B) (p : ℝ)
    (curl : fieldCurl B x = 0) (div : fieldDiv B x = 0) :
    second V B p x = ‖frozen V B x‖^2 +
      ⟪frozen V B x,gradient (fun y => ⟪B y,V y⟫) x⟫ - fieldDiv (secondFlux V B p) x := by
  have db := cb.differentiable one_ne_zero x
  have dv := cv.differentiable (by norm_num) x
  have dt := (total_smooth cb p).differentiable one_ne_zero x
  have a : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp (cv.of_le (by norm_num))).clm_apply cb
  have b : ContDiff ℝ 1 (fun y => cross (cross (V y) (B y)) (transpose V B y)) :=
    (crossBilinear.contDiff.comp a).clm_apply (transpose_smooth cv cb)
  have c : DifferentiableAt ℝ (fun y => total B p y • volumeFlux V y) x :=
    dt.smul ((volume_smooth cv).differentiable one_ne_zero x)
  have add (U W : Space → Space) (du : DifferentiableAt ℝ U x) (dw : DifferentiableAt ℝ W x) :
      fieldDiv (fun y => U y + W y) x = fieldDiv U x + fieldDiv W x := by
    change fieldDiv (U+W) x = _
    simp only [trace_eq,Function.comp_apply,fderiv_add du dw,map_add]
  unfold secondFlux
  rw [add (fun y => cross (cross (V y) (B y)) (transpose V B y)) _
      (b.differentiable one_ne_zero x) c,curl_div_pair a (transpose_smooth cv cb),
    transpose_curl cv db,fieldDiv_smul dt ((volume_smooth cv).differentiable one_ne_zero x),
    QSRank.along,total_rate db,volume_div cv]
  have e : fderiv ℝ V x (B x) =
      frozen V B x + fderiv ℝ B x (V x) + fieldDiv V x • B x :=
    sub_eq_iff_eq_add.mp (transport_eq dv db div)
  rw [second,transport_eq dv db div,contraction_gradient db dv curl,volumeFlux,map_sub,map_smul,
    inner_sub_left,real_inner_smul_left,inner_apply_symm_of_curlOp_eq_zero curl
      (fderiv ℝ V x (V x)) (B x),e]
  simp only [transpose,frozen,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_right]
  ring

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
