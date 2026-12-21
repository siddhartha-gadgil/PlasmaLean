/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyExtension
public import Mathlib.LinearAlgebra.Trace


/-! # Invariance of the vacuum equations under orthogonal coordinate changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Fields Vacuum Forms
open scoped RealInnerProductSpace

theorem rotate_vacuum (e : Space ≃ₗᵢ[ℝ] Space) {Ω : Set Space} {B : Space → Space}
    (v : VacuumField Ω B) : VacuumField (e ⁻¹' Ω) (fun x => e.symm (B (e x))) := by
  let L : Space →L[ℝ] Space := e.toContinuousLinearEquiv
  let R : Space →L[ℝ] Space := e.symm.toContinuousLinearEquiv
  have d (x : Space) (hx : e x ∈ Ω) :
      fderiv ℝ (fun y => e.symm (B (e y))) x = R.comp ((fderiv ℝ B (e x)).comp L) := by
    have db := (v.contDiffOn.contDiffAt (v.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
    exact (R.hasFDerivAt.comp x (db.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  refine ⟨v.isOpen.preimage e.continuous,?_,?_,?_⟩
  · exact R.contDiff.comp_contDiffOn (v.contDiffOn.comp L.contDiff.contDiffOn (fun _ h => h))
  · intro x hx
    have tr (D : Space →L[ℝ] Space) :
        divOp D = LinearMap.trace ℝ Space D.toLinearMap := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp [divOp, Matrix.trace, LinearMap.toMatrix_apply]
    have eq := v.div_eq_zero (e x) hx
    rw [fieldDiv,tr,← LinearMap.trace_conj' _ e.symm.toLinearEquiv] at eq
    rw [fieldDiv,d x hx,tr]
    exact eq
  · intro x hx
    rw [fieldCurl,d x hx,curlOp_eq_zero_iff]
    intro i j
    have eq := inner_apply_symm_of_curlOp_eq_zero (v.curl_eq_zero (e x) hx)
      (e (coordVec j)) (e (coordVec i))
    rw [← e.symm.inner_map_map,← e.symm.inner_map_map (fderiv ℝ B (e x) (e (coordVec i)))] at eq
    simpa [R,L,EuclideanSpace.inner_single_right] using eq

end PlasmaLean.Circular.Construction.Flow.Cauchy
