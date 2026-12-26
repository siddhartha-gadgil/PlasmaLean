/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedGreen

/-! # Normal and area density of a displaced face -/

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

def movedPoint (q : Plane) := Ψ (i.toTestFace.map q)
def conormal (q : Plane) :=
  (fderiv ℝ Ψ (i.toTestFace.map q)).inverse.adjoint (i.N q)
def movedNormal (q : Plane) := ‖conormal Ψ i q‖⁻¹ • conormal Ψ i q
def movedArea (q : Plane) :=
  i.area q * (fderiv ℝ Ψ (i.toTestFace.map q)).det * ‖conormal Ψ i q‖

theorem normal_descends (p q : Plane) (e : i.toTestFace.map p = i.toTestFace.map q) :
    i.N p = i.N q := by
  obtain ⟨m,l,rfl⟩ := i.emb.injective p q e
  exact (i.per _ (fun t => periodic_add_int i.emb.periodicTorus.torusMap_add_θ
    i.emb.periodicTorus.torusMap_add_φ t m l) p).symm

theorem conormal_descends (p q : Plane) (e : i.toTestFace.map p = i.toTestFace.map q) :
    conormal Ψ i p = conormal Ψ i q := by
  simp only [conormal,e,normal_descends i p q e]

theorem movedNormal_descends (p q : Plane) (e : i.toTestFace.map p = i.toTestFace.map q) :
    movedNormal Ψ i p = movedNormal Ψ i q := by
  simp only [movedNormal,conormal_descends Ψ i p q e]

theorem movedArea_descends (p q : Plane) (e : i.toTestFace.map p = i.toTestFace.map q) :
    movedArea Ψ i p = movedArea Ψ i q := by
  simp only [movedArea,conormal_descends Ψ i p q e,e,
    i.descends i.area_periodic.first i.area_periodic.second p q e]

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

variable {Ψ} (h : RegularMove Ψ)
include h

theorem RegularMove.conormal_ne (q : Plane) : conormal Ψ i q ≠ 0 := by
  intro z
  let J := fderiv ℝ Ψ (i.toTestFace.map q)
  have e := congrArg (fun w => ⟪w,J (i.N q)⟫) z
  change ⟪J.inverse.adjoint (i.N q),J (i.N q)⟫ = ⟪(0:Space),J (i.N q)⟫ at e
  rw [ContinuousLinearMap.adjoint_inner_left,(h.invert _).inverse_apply_self,
    real_inner_self_eq_norm_sq,i.unit,inner_zero_left] at e
  norm_num at e

theorem RegularMove.conormal_smooth : ContDiff ℝ 9 (conormal Ψ i) := by
  have cj : ContDiff ℝ 9 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have ci : ContDiff ℝ 9 (fun x => (fderiv ℝ Ψ x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((h.invert x).contDiffAt_map_inverse (n := 9)).comp x cj.contDiffAt
  exact (ContinuousLinearMap.adjoint.contDiff.comp (ci.comp i.ak.contDiff)).clm_apply
    i.normal_analytic.contDiff

theorem RegularMove.normal_smooth : ContDiff ℝ 9 (movedNormal Ψ i) :=
  (((h.conormal_smooth i).norm ℝ (h.conormal_ne i)).inv fun q =>
    norm_ne_zero_iff.mpr (h.conormal_ne i q)).smul (h.conormal_smooth i)

theorem RegularMove.normal_unit (q : Plane) : ‖movedNormal Ψ i q‖ = 1 := by
  rw [movedNormal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.conormal_ne i q))]

theorem RegularMove.area_pos (q : Plane) : 0 < movedArea Ψ i q :=
  mul_pos (mul_pos (jac_positive i.toClockFace q) (h.positive _))
    (norm_pos_iff.mpr (h.conormal_ne i q))

theorem RegularMove.area_smooth : ContDiff ℝ 9 (movedArea Ψ i) := by
  have cj : ContDiff ℝ 9 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have cd : ContDiff ℝ 9 (fun x => (fderiv ℝ Ψ x).det) := by
    simp_rw [det_triple]
    exact ((crossBilinear.contDiff.comp (cj.clm_apply contDiff_const)).clm_apply
      (cj.clm_apply contDiff_const)).inner ℝ (cj.clm_apply contDiff_const)
  exact (i.area_smooth.mul (cd.comp i.ak.contDiff)).mul
    ((h.conormal_smooth i).norm ℝ (h.conormal_ne i))

theorem RegularMove.flux_eq (A : Space → Space) (q : Plane) :
    flux i (fluxPull Ψ A) q =
    movedArea Ψ i q * ⟪A (movedPoint Ψ i q),movedNormal Ψ i q⟫ := by
  have ne := norm_ne_zero_iff.mpr (h.conormal_ne i q)
  rw [SmoothBoundary.flux,fluxPull,real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_right,
    movedArea,movedNormal,real_inner_smul_right]
  change i.area q * (_ * ⟪A (movedPoint Ψ i q),conormal Ψ i q⟫) = _
  field_simp

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
