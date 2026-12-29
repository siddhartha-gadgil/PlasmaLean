/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPull

/-! # Transport of the orientation to the physical meridians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace Meridian

open scoped Classical

open AmbientShift

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_transform (L : Space →L[ℝ] Space) (u v w : Space) :
    ⟪cross (L u) (L v), L w⟫ = L.det * ⟪cross u v,w⟫ := by
  let B : Space →L[ℝ] Space :=
    (EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v +
    (EuclideanSpace.proj 2).smulRight w
  have h : (L.comp B).det = L.det * B.det := by
    exact LinearMap.det_comp L.toLinearMap B.toLinearMap
  rw [det_triple,det_triple B] at h
  simpa [B,coordVec] using h

/-- The sign is certified using the physical tangent vectors and the
physical area and inward normal at the corrected face. -/
def Oriented (L : Map3) (Ψ : Space ≃ₜ Space) (i : CurvedFace) (σ : ℝ) :=
  |σ| = 1 ∧ ∀ q, cross (fderiv ℝ L q (1,0)) (fderiv ℝ L q (0,1)) =
    (σ * movedArea Ψ i q) • movedNormal Ψ i q

theorem oriented {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) {i : CurvedFace} {σ : ℝ}
    {L : Map3} (e : movedPoint Ψ i = L) (ori : Orientation i σ) : Oriented L Ψ i σ := by
  refine ⟨ori.1,fun q => ?_⟩
  let T := fderiv ℝ Ψ (i.toTestFace.map q)
  have d : DifferentiableAt ℝ i.toTestFace.map q := (i.ak _ trivial).differentiableAt
  rw [← e,show movedPoint Ψ i = Ψ ∘ i.toTestFace.map from rfl,
    fderiv_comp _ (r.smooth.differentiable (by norm_num) _) d]
  apply ext_inner_right ℝ
  intro x
  have k := det_transform T (fderiv ℝ i.toTestFace.map q (1,0))
    (fderiv ℝ i.toTestFace.map q (0,1)) (T.inverse x)
  have inv : T.IsInvertible := r.invert _
  rw [inv.self_apply_inverse,ori.2 q,real_inner_smul_left] at k
  have f := r.flux_eq i (fun _ => x) q
  rw [SmoothBoundary.flux,fluxPull,real_inner_smul_left] at f
  simp only [ContinuousLinearMap.comp_apply,real_inner_smul_left]
  rw [k,real_inner_comm x (movedNormal Ψ i q),mul_assoc σ (movedArea Ψ i q),← f,real_inner_comm (T.inverse x) (i.N q)]
  change T.det * (σ * i.area q * ⟪T.inverse x,i.N q⟫) =
    σ * (i.area q * (T.det * ⟪T.inverse x,i.N q⟫))
  ring

end Meridian

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
