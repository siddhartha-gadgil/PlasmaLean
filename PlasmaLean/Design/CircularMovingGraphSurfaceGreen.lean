/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakHarmonic
public import PlasmaLean.Design.CircularMovingTangentialStack

/-! # Surface gradients as scalar Green boundary data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable (i : CurvedFace)

def surfaceLoad (W : Plane → Space) (φ : Space → ℝ) :=
  ∫ q, ⟪gradient φ (i.toTestFace.map q),W q⟫ ∂cellMeasure

def greenVector (b φ : Space → ℝ) : Space → Space :=
  fun x => b x • gradient φ x - φ x • gradient b x

def greenLoad (b φ : Space → ℝ) :=
  ∫ q, flux i (greenVector b φ) q ∂cellMeasure

private theorem triple_projection (n w y : Space) (un : ‖n‖ = 1) :
    ⟪cross (cross w n) y,n⟫ = ⟪y,w⟫ - ⟪w,n⟫ * ⟪y,n⟫ := by
  have e : ⟪cross (cross w n) y,n⟫ =
      ⟪n,n⟫ * ⟪y,w⟫ - ⟪w,n⟫ * ⟪y,n⟫ := by
    rw [PiLp.inner_apply n n]
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [e,real_inner_self_eq_norm_sq,un]
  ring

theorem surface_green (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) {W : Plane → Space} {A : Space → Space}
    {b φ : Space → ℝ} (ca : ContDiff ℝ 2 A) (cb : ContDiff ℝ 2 b) (c : ContDiff ℝ 2 φ)
    (ea : ∀ q, A (i.toTestFace.map q) = cross ((i.area q)⁻¹ • W q) (i.N q))
    (eb : ∀ q, b (i.toTestFace.map q) = ⟪(i.area q)⁻¹ • W q,i.N q⟫)
    (db : ∀ q, ⟪gradient b (i.toTestFace.map q),i.N q⟫ =
      -⟪fieldCurl A (i.toTestFace.map q),i.N q⟫) :
    surfaceLoad i W φ = greenLoad i b φ := by
  have d : ContDiff ℝ 1 (fieldCurl A) := by
    have e : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [e]
    exact curlCLM.contDiff.comp (ca.fderiv_right (by norm_num))
  obtain ⟨cg,z⟩ := gradient_test c
  have c1 : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have a1 : ContDiff ℝ 1 A := ca.of_le (by norm_num)
  let J := fun y => cross (A y) (gradient φ y)
  let H := fun x => φ x • fieldCurl A x
  have cj : ContDiff ℝ 1 J := (crossBilinear.contDiff.comp a1).clm_apply cg
  have ch : ContDiff ℝ 1 H := c1.smul d
  have eq : fieldDiv J = fieldDiv H := by
    funext x
    unfold J H
    rw [curl_div_pair a1 cg,fieldDiv_smul (c1.differentiable one_ne_zero x)
      (d.differentiable one_ne_zero x),show fieldCurl (gradient φ) x = 0 from z x,curl_solenoidal ca,inner_zero_left,
      mul_zero,add_zero,sub_zero,QSRank.along,real_inner_comm,inner_gradient_left]
  have same : (∫ q, flux i J q ∂cellMeasure) = ∫ q, flux i H q ∂cellMeasure := by
    apply neg_injective
    rw [← core_gauss i oi axis ci cj,← core_gauss i oi axis ci ch,eq]
  have cg' : ContDiff ℝ 1 (greenVector b φ) :=
    ((cb.of_le (by norm_num)).smul cg).sub (c1.smul (gradient_test cb).1)
  have m := cell_integrable (flux_cont i cg'.continuous)
  have n := cell_integrable (flux_cont i cj.continuous)
  unfold greenLoad surfaceLoad
  rw [← add_sub_cancel_right (∫ q, flux i (greenVector b φ) q ∂cellMeasure)
    (∫ q, flux i J q ∂cellMeasure),← integral_add m n,same,
    ← integral_sub (show Integrable (fun q => flux i (greenVector b φ) q + flux i J q) cellMeasure from m.add n) (cell_integrable (flux_cont i ch.continuous))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [SmoothBoundary.flux,J,H,greenVector,inner_sub_left,
    real_inner_smul_left,ea,eb,db,triple_projection _ _ _ (i.unit q),real_inner_smul_right]
  have p : 0 < i.area q := jac_positive i.toClockFace _
  field_simp
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
