/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMetricSup

/-! # Dependence of the pulled-back graph metric on the boundary parameters -/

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
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

/-- Jacobian of the ambient graph deformation. -/
def jac (t : X) (x : Space) := fderiv ℝ (fun y => y + D t y) x

/-- Pullback of the Dirichlet metric, evaluated on the reference domain. -/
def metric (t : X) (x : Space) : Space →L[ℝ] Space :=
  |(jac D t x).det| • (jac D t x).inverse.comp (jac D t x).inverse.adjoint

theorem jac_zero (x : Space) : jac D 0 x = ContinuousLinearMap.id ℝ Space := by
  simp [jac]

private theorem jac_fixed (cp : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    (t : X) (x : Space) (hx : x ∉ L) : jac D t x = ContinuousLinearMap.id ℝ Space := by
  have e : (fun y => y + D t y) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [fix t y hy]
  rw [jac,e.fderiv_eq,fderiv_id]

theorem metric_zero (x : Space) : metric D 0 x = ContinuousLinearMap.id ℝ Space := by
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [metric,jac_zero,di,ContinuousLinearMap.adjoint_id]

private theorem smooth_det : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ ∞
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

private def tensor (A : Space →L[ℝ] Space) := |A.det| • A.inverse.comp A.inverse.adjoint

private theorem tensor_smooth : ContDiffAt ℝ 1 tensor (ContinuousLinearMap.id ℝ Space) := by
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  have c : ContDiffAt ℝ 1 (fun A : Space →L[ℝ] Space => |A.det|)
      (ContinuousLinearMap.id ℝ Space) := by
    apply (smooth_det.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [smooth_det.continuous.continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < (ContinuousLinearMap.id ℝ Space).det by rw [di]; exact zero_lt_one))] with A h
    exact abs_of_pos h
  have inv : (ContinuousLinearMap.id ℝ Space).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have ci := inv.contDiffAt_map_inverse (n := 1)
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact c.smul (ci.clm_comp (adj.contDiff.contDiffAt.comp _ ci))

theorem jac_smooth (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2)) :
    ContDiff ℝ 1 (Function.uncurry (jac D)) := by
  have c : ContDiff ℝ 2 (Function.uncurry (fun p : X × Space => fun y => y + D p.1 y)) :=
    contDiff_snd.add (sm.comp (contDiff_fst.fst.prodMk contDiff_snd))
  exact c.fderiv contDiff_snd (by norm_num)

/-- A fixed compact support turns the local tensor formula into a C¹ family
of bounded matrix fields in a neighborhood of zero displacement. -/
theorem graph_metric (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) :
    ∃ A : X → ShapeCoefficient, ContDiffAt ℝ 1 A 0 ∧
      ∀ᶠ t in 𝓝 (0:X), ∀ x, A t x = metric D t x := by
  refine sup_regular (metric D) cp (a := ContinuousLinearMap.id ℝ Space) ?_ ?_
  · intro t x hx
    have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
    simp [metric,jac_fixed D cp fix t x hx,di,ContinuousLinearMap.adjoint_id]
  obtain ⟨V,hV,op,hv⟩ := _root_.mem_nhds_iff.mp (tensor_smooth.eventually (by simp))
  let U := (Function.uncurry (jac D)) ⁻¹' V
  have ou : IsOpen U := op.preimage (jac_smooth D sm).continuous
  have sub : ({0} : Set X) ×ˢ L ⊆ U := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
    change jac D 0 x ∈ V
    rwa [jac_zero]
  obtain ⟨W,Z,ow,_,ww,zz,inc⟩ := generalized_tube_lemma isCompact_singleton cp ou sub
  filter_upwards [ow.mem_nhds (ww (mem_singleton _))] with t ht x
  have m : jac D t x ∈ V := by
    by_cases hx : x ∈ L
    · exact inc (show (t,x) ∈ W ×ˢ Z from ⟨ht,zz hx⟩)
    rwa [jac_fixed D cp fix _ _ hx]
  exact (show ContDiffAt ℝ 1 tensor (jac D t x) from hV m).comp (t,x)
    (jac_smooth D sm).contDiffAt

open scoped ShapeCoefficient

/-- Compression of a matrix family to the closed space of gradients. -/
def compress (U : Set Space) (A : X → ShapeCoefficient) (t : X) :
    gradientSpace U →L[ℝ] gradientSpace U :=
  (gradientSpace U).orthogonalProjectionOnto.comp
    ((multiplier U (A t)).comp (gradientSpace U).subtypeL)

variable (U : Set Space) {A : X → ShapeCoefficient}

theorem compress_smooth (c : ContDiffAt ℝ 1 A 0) : ContDiffAt ℝ 1 (compress U A) 0 :=
  contDiffAt_const.clm_comp (((multiplier U).contDiff.contDiffAt.comp 0 c).clm_comp
    contDiffAt_const)

theorem compress_pair {t : X} (e : ∀ x, A t x = metric D t x) (u v : gradientSpace U) :
    ⟪compress U A t u,v⟫ = ∫ x in U, ⟪metric D t x (u.val x),v.val x⟫ := by
  change ⟪(gradientSpace U).orthogonalProjectionOnto
    (multiplier U (A t) u.val),v⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply (A t) u.val] with x hx
  rw [hx,e]

theorem compress_zero (e : ∀ x, A 0 x = metric D 0 x) :
    compress U A 0 = ContinuousLinearMap.id ℝ (gradientSpace U) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [compress_pair D U e]
  simp only [metric_zero,ContinuousLinearMap.id_apply]
  exact (L2.inner_def u.val v.val).symm

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
