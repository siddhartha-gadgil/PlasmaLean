/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationLayers

/-! # The corrected normal coordinate Jacobian agrees with the physical area density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem det_triple (A : Space →L[ℝ] Space) :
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

theorem det_transfer (e : BoxPoint ≃L[ℝ] Space) (D : BoxPoint →L[ℝ] Space) :
    (e.symm.toContinuousLinearMap.comp D).det =
    (D.comp e.symm.toContinuousLinearMap).det := by
  change LinearMap.det _ = LinearMap.det _
  rw [← LinearMap.det_conj _ e.toLinearEquiv]
  congr 1
  ext x : 1
  change e (e.symm (D (e.symm x))) = _
  rw [e.apply_symm_apply]
  rfl


def signed (Ψ : Space ≃ₜ Space) (i : CurvedFace) (z : BoxPoint) :=
  (cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ (line Ψ i) z)).det

theorem tangent (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) (w : BoxPoint) :
    fderiv ℝ (line Ψ i) (0,p) w =
      fderiv ℝ (movedPoint Ψ i) p w.2 + w.1 • outward Ψ i p := by
  have u := (h.smooth.differentiable (by norm_num) (i.map p)).hasFDerivAt.comp p
    (i.ak p trivial).differentiableAt.hasFDerivAt
  have n := ((h.normal_smooth i).differentiable (by norm_num) p).hasFDerivAt.neg
  have dh := (u.comp ((0 : ℝ),p) (hasFDerivAt_snd (𝕜 := ℝ))).add
    ((hasFDerivAt_fst (𝕜 := ℝ)).smul (n.comp (0,p) (hasFDerivAt_snd (𝕜 := ℝ))))
  change fderiv ℝ ((Ψ ∘ i.map) ∘ Prod.snd +
    (Prod.fst : BoxPoint → ℝ) • ((-movedNormal Ψ i) ∘ Prod.snd)) (0,p) w =
      fderiv ℝ (Ψ ∘ i.map) p w.2 + _
  rw [dh.fderiv,u.fderiv]
  simp [outward]

theorem perpendicular (h : RegularMove Ψ) (i : CurvedFace) (p q : Plane) :
    ⟪fderiv ℝ (movedPoint Ψ i) p q,outward Ψ i p⟫ = 0 := by
  rw [outward,inner_neg_right]
  change -⟪fderiv ℝ (Ψ ∘ i.map) p q,movedNormal Ψ i p⟫ = 0
  rw [fderiv_comp (f := i.map) p (h.smooth.differentiable (by norm_num) _)
    (i.ak p trivial).differentiableAt,ContinuousLinearMap.comp_apply,moved_perp h,neg_zero]

theorem length (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) : ‖outward Ψ i p‖ = 1 := by
  rw [outward,norm_neg,h.normal_unit]

theorem face (h : RegularMove Ψ) (i : CurvedFace) (q : Plane) :
    |signed Ψ i (0,q)| = faceJac (movedPoint Ψ i) q := by
  let D := fderiv ℝ (line Ψ i) (0,q)
  let A := D.comp cartEquiv.symm.toContinuousLinearMap
  have col (j : Fin 3) : A (coordVec j) =
      D ((coordVec j) 0,(coordVec j) 1,(coordVec j) 2) := rfl
  unfold signed
  rw [det_transfer]
  change |A.det| = _
  rw [det_triple,col,col,col]
  simp [coordVec,D,tangent h i q]
  unfold faceJac
  rw [← Real.sqrt_sq_eq_abs,triple_sq]
  simp [show ((0,0):Plane) = 0 from rfl,perpendicular h,length h]

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
