/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedNormal

/-! # Green pairing for a physical surface derivative -/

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
open AmbientShift
open scoped ContDiff

open Fields.QSRank

variable (Ψ : Space ≃ₜ Space) (i : CurvedFace)

def movedLoad (W : Plane → Space) (φ : Space → ℝ) :=
  ∫ q, ⟪gradient φ (movedPoint Ψ i q),W q⟫ ∂cellMeasure

variable {Ψ} (h : RegularMove Ψ)

private theorem triple_projection (n w y : Space) (un : ‖n‖ = 1) :
    ⟪cross (cross w n) y,n⟫ = ⟪y,w⟫ - ⟪w,n⟫ * ⟪y,n⟫ := by
  have e : ⟪cross (cross w n) y,n⟫ =
      ⟪n,n⟫ * ⟪y,w⟫ - ⟪w,n⟫ * ⟪y,n⟫ := by
    rw [PiLp.inner_apply n n]
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [e,real_inner_self_eq_norm_sq,un]
  ring

include h in
theorem RegularMove.surface_green (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) {W : Plane → Space} {A : Space → Space}
    {b φ : Space → ℝ} (ca : ContDiff ℝ 2 A) (cb : ContDiff ℝ 2 b) (c : ContDiff ℝ 2 φ)
    (ea : ∀ q, A (movedPoint Ψ i q) = cross ((movedArea Ψ i q)⁻¹ • W q) (movedNormal Ψ i q))
    (eb : ∀ q, b (movedPoint Ψ i q) = ⟪(movedArea Ψ i q)⁻¹ • W q,movedNormal Ψ i q⟫)
    (db : ∀ q, ⟪gradient b (movedPoint Ψ i q),movedNormal Ψ i q⟫ =
      -⟪fieldCurl A (movedPoint Ψ i q),movedNormal Ψ i q⟫) :
    movedLoad Ψ i W φ = movedGreen Ψ i b φ := by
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
  have same : (∫ q, flux i (fluxPull Ψ J) q ∂cellMeasure) = ∫ q, flux i (fluxPull Ψ H) q ∂cellMeasure := by
    change movedFlux Ψ i J = movedFlux Ψ i H
    apply neg_injective
    rw [← h.gauss i oi axis ci cj,← h.gauss i oi axis ci ch,eq]
  have cg' : ContDiff ℝ 1 (greenVector b φ) :=
    ((cb.of_le (by norm_num)).smul cg).sub (c1.smul (gradient_test cb).1)
  have fi {Z : Space → Space} (cz : ContDiff ℝ 1 Z) :=
    cell_integrable (flux_cont i
      (flux_divergence (h.smooth.of_le (by norm_num)) h.invert cz).1.continuous)
  have m := fi cg'
  have n := fi cj
  unfold movedGreen movedFlux movedLoad
  rw [← add_sub_cancel_right (∫ q, flux i (fluxPull Ψ (greenVector b φ)) q ∂cellMeasure)
    (∫ q, flux i (fluxPull Ψ J) q ∂cellMeasure),← integral_add m n,same,
    ← integral_sub (show Integrable (fun q => flux i (fluxPull Ψ (greenVector b φ)) q + flux i (fluxPull Ψ J) q) cellMeasure from m.add n) (fi ch)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [h.flux_eq,J,H,greenVector,inner_sub_left,
    real_inner_smul_left,ea,eb,db,triple_projection _ _ _ (h.normal_unit i q),real_inner_smul_right]
  have p : 0 < movedArea Ψ i q := h.area_pos i q
  field_simp
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
