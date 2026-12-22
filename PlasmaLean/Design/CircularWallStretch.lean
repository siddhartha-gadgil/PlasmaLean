/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPiola

/-! # Jacobian of a variable normal stretch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist



def stretch (b : Label) (p : BoxPoint) : BoxPoint := (p.1*b p.2,p.2)

theorem stretch_regular {b : Label} (cb : ContDiff ℝ 1 b) : ContDiff ℝ 1 (stretch b) :=
  (contDiff_fst.mul (cb.comp contDiff_snd)).prodMk contDiff_snd

theorem stretch_det {b : Label} (cb : ContDiff ℝ 1 b) (p : BoxPoint) :
    (fderiv ℝ (stretch b) p).det = b p.2 := by
  let D := fderiv ℝ (stretch b) p
  have der (v : BoxPoint) : D v = (p.1 * fderiv ℝ b p.2 v.2 + b p.2 * v.1,v.2) := by
    have hb := (cb.differentiable one_ne_zero p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ))
    have eq : D = _ := (((hasFDerivAt_fst (𝕜 := ℝ)).mul hb).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
    rw [eq]
    simp
  let C := cartEquiv.toLinearEquiv.conj D.toLinearMap
  have col (j : Fin 3) : C (EuclideanSpace.single j 1) =
      cartBox (D ((coordVec j) 0,(coordVec j) 1,(coordVec j) 2)) := rfl
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_conj _ cartEquiv.toLinearEquiv]
  change LinearMap.det C = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,col,der,cartBox,coordVec,show ((0,0) : Plane) = 0 by rfl]

theorem stretch_jac {b : Label} (cb : ContDiff ℝ 1 b) (i : CurvedFace) (p : BoxPoint) :
    boxJac cartEquiv (i.tube ∘ stretch b) p =
      boxJac cartEquiv i.tube (stretch b p) * |b p.2| := by
  have dt := (i.tube_analytic i.normal_analytic (stretch b p) trivial).differentiableAt
  have ds := (stretch_regular cb).differentiable one_ne_zero p
  unfold boxJac
  rw [fderiv_comp p dt ds, ← abs_mul, ← stretch_det cb p]
  exact congrArg abs (LinearMap.det_comp
    (cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ i.tube (stretch b p))).toLinearMap
    (fderiv ℝ (stretch b) p).toLinearMap)

end Persist

end PlasmaLean.Circular.Construction.Flow
