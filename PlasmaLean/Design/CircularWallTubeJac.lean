/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeLocal

/-! # The normal tube Jacobian at radius zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

open scoped NNReal RealInnerProductSpace

def cartBox (p : BoxPoint) : Space := WithLp.toLp 2 ![p.1,p.2.1,p.2.2]

def cartEquiv : BoxPoint ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := cartBox
    invFun := fun x => (x 0,x 1,x 2)
    left_inv := fun _ => rfl
    right_inv := by intro x; ext j; fin_cases j <;> rfl
    map_add' := by intro x y; ext j; fin_cases j <;> rfl
    map_smul' := by intro a x; ext j; fin_cases j <;> rfl }

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem triple_sq (a b c : Space) :
    ⟪cross a b,c⟫^2 =
      ⟪a,a⟫*(⟪b,b⟫*⟪c,c⟫ - ⟪b,c⟫^2) - ⟪b,a⟫*(⟪b,a⟫*⟪c,c⟫ - ⟪c,a⟫*⟪b,c⟫)
      + ⟪c,a⟫*(⟪b,a⟫*⟪b,c⟫ - ⟪c,a⟫*⟪b,b⟫) := by
  simp only [PiLp.inner_apply]
  simp [cross,crossProduct,Fin.sum_univ_three]
  ring

private theorem det_transfer (e : BoxPoint ≃L[ℝ] Space) (D : BoxPoint →L[ℝ] Space) :
    (e.symm.toContinuousLinearMap.comp D).det =
    (D.comp e.symm.toContinuousLinearMap).det := by
  change LinearMap.det _ = LinearMap.det _
  rw [← LinearMap.det_conj _ e.toLinearEquiv]
  congr 1
  ext x : 1
  change e (e.symm (D (e.symm x))) = _
  rw [e.apply_symm_apply]
  rfl

theorem CurvedFace.tube_jac (i : CurvedFace) (an : AnalyticOnNhd ℝ i.N univ)
    (e : BoxPoint ≃L[ℝ] Space) (q : Plane) :
    boxJac e i.tube (0,q) = boxJac e cartBox (0,q) * i.area q := by
  let D := fderiv ℝ i.tube (0,q)
  let A := D.comp cartEquiv.symm.toContinuousLinearMap
  let F := cartEquiv.toContinuousLinearMap.comp e.symm.toContinuousLinearMap
  have dc : fderiv ℝ cartBox (0,q) = cartEquiv.toContinuousLinearMap :=
    cartEquiv.hasFDerivAt.fderiv
  have de : D.comp e.symm.toContinuousLinearMap = A.comp F := by
    ext x : 1
    change D (e.symm x) = D (cartEquiv.symm (cartEquiv (e.symm x)))
    rw [cartEquiv.symm_apply_apply]
  have md : (A.comp F).det = A.det * F.det :=
    LinearMap.det_comp A.toLinearMap F.toLinearMap
  unfold boxJac
  rw [dc, det_transfer, det_transfer e cartEquiv.toContinuousLinearMap, de,md,abs_mul,mul_comm]
  congr 1
  have col (j : Fin 3) : A (coordVec j) =
      D ((coordVec j) 0,(coordVec j) 1,(coordVec j) 2) := rfl
  rw [det_triple, col, col, col]
  simp [coordVec,D,i.tube_deriv an q]
  unfold CurvedFace.area faceJac
  rw [← Real.sqrt_sq_eq_abs, triple_sq]
  simp [show ((0,0):Plane) = 0 from rfl, i.normal,i.unit]

end Persist

end PlasmaLean.Circular.Construction.Flow
