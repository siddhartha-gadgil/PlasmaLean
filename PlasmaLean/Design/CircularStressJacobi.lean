/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarConstruction
public import PlasmaLean.Design.CircularWholeVariation
public import PlasmaLean.Design.CircularLiouville

/-! # Jacobi's determinant formula for Euclidean variational flows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

theorem determinant {J : ℝ → Space →L[ℝ] Space} {A : ℝ → Space →L[ℝ] Space}
    (dj : ∀ t, HasDerivAt J ((A t).comp (J t)) t) (t : ℝ) :
    HasDerivAt (fun u => (J u).det) (divOp (A t) * (J t).det) t := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let mat (L : Space →L[ℝ] Space) := LinearMap.toMatrix b b L.toLinearMap
  have entry (L : Space →L[ℝ] Space) (i j : Fin 3) : mat L i j = L (coordVec j) i := by
    simp [mat,b,LinearMap.toMatrix_apply]
  have comp : mat (A t) * mat (J t) = mat ((A t).comp (J t)) := by
    unfold mat
    rw [← LinearMap.toMatrix_comp]
    rfl
  have d (i j : Fin 3) :
      HasDerivAt (fun u => mat (J u) i j) ((mat (A t) * mat (J t)) i j) t := by
    rw [comp]
    simp only [entry]
    let L := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (coordVec j))
    exact L.hasFDerivAt.comp_hasDerivAt t (dj t)
  have det (L : Space →L[ℝ] Space) : (mat L).det = L.det := LinearMap.det_toMatrix b _
  simpa only [entry,det,divOp] using Liouville.jacobi (J := fun u => mat (J u)) (A := mat (A t)) d

end PlasmaLean.Circular.Construction.Flow.Stress
