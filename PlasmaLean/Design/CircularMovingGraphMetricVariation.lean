/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMetric

/-! # First variation of the graph metric in the fixed gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace GraphMetric

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space))

/-- The linearized Dirichlet tensor for a prescribed ambient velocity. -/
def firstVariation (V : Space → Space) (x : Space) : Space →L[ℝ] Space :=
  fieldDiv V x • ContinuousLinearMap.id ℝ Space -
    fderiv ℝ V x - (fderiv ℝ V x).adjoint

private theorem triple (A : Space →L[ℝ] Space) :
    A.det = ⟪cross (A (Vacuum.coordVec 0)) (A (Vacuum.coordVec 1)),A (Vacuum.coordVec 2)⟫ := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,Vacuum.coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_rate {J : ℝ → Space →L[ℝ] Space} {M : Space →L[ℝ] Space}
    (h : HasDerivAt J M 0) (e : J 0 = ContinuousLinearMap.id ℝ Space) :
    HasDerivAt (fun r => |(J r).det|) (divOp M) 0 := by
  have c (i : Fin 3) : HasDerivAt (fun s => J s (Vacuum.coordVec i)) (M (Vacuum.coordVec i)) 0 :=
    by simpa using h.clm_apply (hasDerivAt_const _ (Vacuum.coordVec i))
  have d := ((crossBilinear.hasFDerivAt.comp_hasDerivAt 0 (c 0)).clm_apply (c 1)).inner ℝ (c 2)
  have a : HasDerivAt (fun r => (J r).det) (divOp M) 0 := by
    simp_rw [triple]
    convert d using 1
    · rfl
    simp [e,divOp,Vacuum.coordVec,crossBilinear_apply,cross,crossProduct,
      PiLp.inner_apply,Fin.sum_univ_three]
    ring
  apply a.congr_of_eventuallyEq
  have pos : 0 < (J 0).det := by
    rw [e,show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id]
    exact zero_lt_one
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds pos)] with s hs using abs_of_pos hs

private theorem inverse_rate {J : ℝ → Space →L[ℝ] Space} {M : Space →L[ℝ] Space}
    (h : HasDerivAt J M 0) (e : J 0 = ContinuousLinearMap.id ℝ Space) :
    HasDerivAt (fun r => (J r).inverse) (-M) 0 := by
  have inv : (J 0).IsInvertible := e ▸ ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have d := ((inv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 h
  have j := d.clm_comp h
  have eq : (fun r => (J r).inverse.comp (J r)) =ᶠ[𝓝 0] fun _ => ContinuousLinearMap.id ℝ Space := by
    filter_upwards [h.continuousAt.eventually inv.eventually_nhds] with r hr using hr.inverse_comp_self
  have a := j.unique ((hasDerivAt_const 0 (ContinuousLinearMap.id ℝ Space)).congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,e,ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] at a
  convert d using 1
  · rfl
  rw [e]
  exact (eq_neg_of_add_eq_zero_left a).symm

theorem metric_rate (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2)) (t : X) (x : Space) :
    HasDerivAt (fun r : ℝ => metric D (r • t) x) (firstVariation (D t) x) 0 := by
  let J := fun r : ℝ => jac D (r • t) x
  have e : J 0 = ContinuousLinearMap.id ℝ Space := by simp [J,jac_zero]
  have cx : ContDiff ℝ 2 (D t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have d := cx.differentiable (by norm_num) x
  have h : HasDerivAt J (fderiv ℝ (D t) x) 0 := by
    have eq : J = fun r : ℝ => ContinuousLinearMap.id ℝ Space + r • fderiv ℝ (D t) x := by
      funext r
      unfold J jac
      rw [map_smul]
      change fderiv ℝ (id + r • D t) x = _
      rw [fderiv_add differentiableAt_id (d.const_smul r),fderiv_id,fderiv_const_smul d]
    rw [eq]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ (D t) x)).const_add
      (ContinuousLinearMap.id ℝ Space)
  have di := inverse_rate h e
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have da : HasDerivAt (fun r => (J r).inverse.adjoint) (-(fderiv ℝ (D t) x).adjoint) 0 := by
    have a := adj.hasFDerivAt.comp_hasDerivAt 0 di
    rw [map_neg] at a
    exact a
  have f := (det_rate h e).smul (di.clm_comp da)
  convert f using 1
  · rfl
  have det : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [e,det,firstVariation,fieldDiv,ContinuousLinearMap.adjoint_id]
  abel

open scoped ShapeCoefficient

variable {A : X → ShapeCoefficient}

/-- The derivative in uniform norm is represented pointwise by the
linearized Dirichlet tensor. -/
theorem metric_fderiv (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (c : ContDiffAt ℝ 1 A 0) (eq : ∀ᶠ t in 𝓝 (0:X), ∀ x, A t x = metric D t x)
    (t : X) (x : Space) :
    (fderiv ℝ A 0 t) x = firstVariation (D t) x := by
  let ev : ShapeCoefficient →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
  have path : HasDerivAt (fun r : ℝ => r • t) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const t
  have d : HasDerivAt (fun r : ℝ => A (r • t)) (fderiv ℝ A 0 t) 0 := by
    have a : HasFDerivAt A (fderiv ℝ A 0) ((0:ℝ) • t) := by
      rw [zero_smul]
      exact (c.differentiableAt one_ne_zero).hasFDerivAt
    exact a.comp_hasDerivAt 0 path
  apply (ev.hasFDerivAt.comp_hasDerivAt 0 d).unique
  apply (metric_rate D sm t x).congr_of_eventuallyEq
  have lim : Tendsto (fun r : ℝ => r • t) (𝓝 0) (𝓝 (0:X)) := by
    simpa using path.continuousAt.tendsto
  filter_upwards [lim.eventually eq] with r hr using hr x

/-- Differentiating the compressed operator computes the same integral as
inserting the tensor variation before projecting onto gradients. -/
theorem compress_fderiv_pair (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (c : ContDiffAt ℝ 1 A 0) (eq : ∀ᶠ t in 𝓝 (0:X), ∀ x, A t x = metric D t x)
    (U : Set Space) (t : X) (u v : gradientSpace U) :
    ⟪fderiv ℝ (compress U A) 0 t u,v⟫ =
      ∫ x in U, ⟪firstVariation (D t) x (u.val x),v.val x⟫ := by
  let P := (gradientSpace U).orthogonalProjectionOnto
  let I := (gradientSpace U).subtypeL
  have path : HasDerivAt (fun r : ℝ => r • t) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const t
  have along_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}
      (cf : ContDiffAt ℝ 1 F 0) :
      HasDerivAt (fun r : ℝ => F (r • t)) (fderiv ℝ F 0 t) 0 := by
    have a : HasFDerivAt F (fderiv ℝ F 0) ((0:ℝ) • t) := by
      rw [zero_smul]
      exact (cf.differentiableAt one_ne_zero).hasFDerivAt
    exact a.comp_hasDerivAt 0 path
  have d := (multiplier U).hasFDerivAt.comp_hasDerivAt 0 (along_line c)
  have f := (hasDerivAt_const (0:ℝ) P).clm_comp (d.clm_comp (hasDerivAt_const (0:ℝ) I))
  have g := (along_line (compress_smooth U c)).unique f
  simp only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,zero_add,add_zero] at g
  rw [g]
  change ⟪(gradientSpace U).orthogonalProjectionOnto
    (multiplier U (fderiv ℝ A 0 t) u.val),v⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply (fderiv ℝ A 0 t) u.val] with x hx
  rw [hx,metric_fderiv D sm c eq]

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
