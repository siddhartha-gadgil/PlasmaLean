/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackVacuum
public import PlasmaLean.Design.CircularMovingGraphGreenMatch

/-! # The divergence formula on a displaced domain -/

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

def fluxPull (Φ A : Space → Space) (x : Space) :=
  (fderiv ℝ Φ x).det • (fderiv ℝ Φ x).inverse (A (Φ x))

variable {Φ A : Space → Space} (p : ContDiff ℝ 3 Φ)
  (inv : ∀ x, (fderiv ℝ Φ x).IsInvertible)

include p inv in
theorem flux_constant (w : Space) : ContDiff ℝ 1 (fluxPull Φ (fun _ => w)) ∧
    ∀ x, fieldDiv (fluxPull Φ (fun _ => w)) x = 0 := by
  let L := crossBilinear ((2:ℝ)⁻¹ • w)
  have z (y) : fieldCurl L y = w := by
    rw [fieldCurl,ContinuousLinearMap.fderiv,Forms.curlOp_eq_curl]
    unfold L
    rw [curl_rotation,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have eq : fluxPull Φ (fun _ => w) = fieldCurl (covector Φ L) := by
    funext x
    rw [curl_covector (p.of_le (by norm_num)) L.contDiff x (inv x),z]
    rfl
  have c := covector_smooth (n := 2) p (A := L) L.contDiff
  rw [eq]
  refine ⟨?_,curl_solenoidal c⟩
  have e : fieldCurl (covector Φ L) = curlCLM ∘ fderiv ℝ (covector Φ L) := by
    funext x
    rw [fieldCurl,Forms.curlOp_eq_curl]
    rfl
  rw [e]
  exact curlCLM.contDiff.comp (c.fderiv_right (by norm_num))

include p inv in
private theorem flux_component (c : ContDiff ℝ 1 A) (i : Fin 3) :
    let Y := fun x => A (Φ x) i • fluxPull Φ (fun _ => coordVec i) x
    ContDiff ℝ 1 Y ∧ ∀ x, fieldDiv Y x =
      (fderiv ℝ Φ x).det * fderiv ℝ A (Φ x) (coordVec i) i := by
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have q : ContDiff ℝ 1 Φ := p.of_le (by norm_num)
  have f : ContDiff ℝ 1 (fun x => A (Φ x) i) := P.contDiff.comp (c.comp q)
  obtain ⟨b,d⟩ := flux_constant p inv (coordVec i)
  refine ⟨f.smul b,fun x => ?_⟩
  rw [fieldDiv_smul (f.differentiable one_ne_zero x) (b.differentiable one_ne_zero x),
    d,mul_zero,add_zero,QSRank.along]
  have h := P.hasFDerivAt.comp x ((c.differentiable one_ne_zero (Φ x)).hasFDerivAt.comp x
    (q.differentiable one_ne_zero x).hasFDerivAt)
  change fderiv ℝ (P ∘ (A ∘ Φ)) x _ = _
  rw [h.fderiv,fluxPull,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,(inv x).self_apply_inverse]
  rfl

private theorem div_add {Y Z : Space → Space} (a : ContDiff ℝ 1 Y) (b : ContDiff ℝ 1 Z)
    (x : Space) : fieldDiv (Y+Z) x = fieldDiv Y x + fieldDiv Z x := by
  rw [fieldDiv,fderiv_add (a.differentiable one_ne_zero x) (b.differentiable one_ne_zero x)]
  simp [fieldDiv,divOp,Finset.sum_add_distrib]

include p inv in
theorem flux_divergence (c : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (fluxPull Φ A) ∧
      ∀ x, fieldDiv (fluxPull Φ A) x = (fderiv ℝ Φ x).det * fieldDiv A (Φ x) := by
  let Y := fun (i : Fin 3) x => A (Φ x) i • fluxPull Φ (fun _ => coordVec i) x
  have eq : fluxPull Φ A = Y 0 + Y 1 + Y 2 := by
    funext x
    let L := (fderiv ℝ Φ x).det • (fderiv ℝ Φ x).inverse
    change L (A (Φ x)) = A (Φ x) 0 • L (coordVec 0) + A (Φ x) 1 • L (coordVec 1) +
      A (Φ x) 2 • L (coordVec 2)
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [coordVec]
  have r (i) : ContDiff ℝ 1 (Y i) := (flux_component p inv c i).1
  have d (i x) : fieldDiv (Y i) x = _ := (flux_component p inv c i).2 x
  rw [eq]
  refine ⟨((r 0).add (r 1)).add (r 2),fun x => ?_⟩
  rw [div_add (Y := Y 0 + Y 1) ((r 0).add (r 1)) (r 2),div_add (r 0) (r 1),d,d,d]
  simp [fieldDiv,divOp,Fin.sum_univ_three,mul_add]

structure RegularMove (Ψ : Space ≃ₜ Space) : Prop where
  smooth : ContDiff ℝ 15 Ψ
  invert : ∀ x, (fderiv ℝ Ψ x).IsInvertible
  positive : ∀ x, 0 < (fderiv ℝ Ψ x).det

variable {Ψ : Space ≃ₜ Space} (h : RegularMove Ψ)
include h

theorem RegularMove.backward : ContDiff ℝ 15 Ψ.symm := by
  choose L hl using h.invert
  apply Ψ.contDiff_symm (f₀' := L) _ h.smooth
  intro x
  rw [hl x]
  exact (h.smooth.differentiable (by norm_num) x).hasFDerivAt

theorem RegularMove.div_change {U : Set Space} (mu : MeasurableSet U) (c : ContDiff ℝ 1 A) :
    (∫ y in Ψ '' U, fieldDiv A y) = ∫ x in U, fieldDiv (fluxPull Ψ A) x := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [(flux_divergence (h.smooth.of_le (by norm_num)) h.invert c).2,
    smul_eq_mul,abs_of_pos (h.positive x)]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
