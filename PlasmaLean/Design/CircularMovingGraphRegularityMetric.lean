/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolve

/-! # Spatial regularity of graph coefficients for small displacements -/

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

private theorem jac_off (cp : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    (t : X) (x : Space) (hx : x ∉ L) : jac D t x = ContinuousLinearMap.id ℝ Space := by
  have e : (fun y => y + D t y) =ᶠ[𝓝 x] id := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [fix t y hy]
  rw [jac,e.fderiv_eq,fderiv_id]

/-- The graph tensor is Euclidean outside the compact support of the deformation. -/
theorem metric_off (cp : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    (t : X) (x : Space) (hx : x ∉ L) :
    metric D t x = ContinuousLinearMap.id ℝ Space := by
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [metric,jac_off D cp fix t x hx,di,ContinuousLinearMap.adjoint_id]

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

private theorem tensor_smooth (n : ℕ) : ContDiffAt ℝ n tensor (ContinuousLinearMap.id ℝ Space) := by
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  have c : ContDiffAt ℝ n (fun A : Space →L[ℝ] Space => |A.det|)
      (ContinuousLinearMap.id ℝ Space) := by
    apply (smooth_det.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [smooth_det.continuous.continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < (ContinuousLinearMap.id ℝ Space).det by rw [di]; exact zero_lt_one))] with A h
    exact abs_of_pos h
  have inv : (ContinuousLinearMap.id ℝ Space).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have ci := inv.contDiffAt_map_inverse (n := n)
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact c.smul (ci.clm_comp (adj.contDiff.contDiffAt.comp _ ci))

/-- A uniform neighborhood at a prescribed finite order. Higher regularity is
needed only in the spatial variable, separately at each displacement. -/
theorem metric_spatial (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0:X), ContDiff ℝ (n+1) (D t) → ContDiff ℝ n (metric D t) := by
  obtain ⟨V,hV,op,hv⟩ := _root_.mem_nhds_iff.mp ((tensor_smooth n).eventually (by simp))
  let U := (Function.uncurry (jac D)) ⁻¹' V
  have ou : IsOpen U := op.preimage (jac_smooth D sm).continuous
  have sub : ({0} : Set X) ×ˢ L ⊆ U := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
    change jac D 0 x ∈ V
    rwa [jac_zero]
  obtain ⟨W,Z,ow,_,ww,zz,inc⟩ := generalized_tube_lemma isCompact_singleton cp ou sub
  filter_upwards [ow.mem_nhds (ww (mem_singleton _))] with t ht reg
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have m : jac D t x ∈ V := by
    by_cases hx : x ∈ L
    · exact inc (show (t,x) ∈ W ×ˢ Z from ⟨ht,zz hx⟩)
    rwa [jac_off D cp fix _ _ hx]
  have cj : ContDiff ℝ n (jac D t) := (contDiff_id.add reg).fderiv_right le_rfl
  exact (show ContDiffAt ℝ n tensor (jac D t x) from hV m).comp x cj.contDiffAt

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
