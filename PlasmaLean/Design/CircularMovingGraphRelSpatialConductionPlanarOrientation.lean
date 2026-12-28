/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPeriods
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionAxis
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDevice
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Closed pullback and oriented meridional direction on corrected faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    {B F : Space → Space} {U D : Set Space} {σ : ℝ}

/-- The sign compares the displayed chart area to the *inward* normal.
The physical normal from the left state to the right is its negative. -/
def Oriented (Ψ : Space ≃ₜ Space) (i : CurvedFace) (T : AnglePoint → Space) (σ : ℝ) :=
  |σ| = 1 ∧ ∀ q, cross (fderiv ℝ T q (1,0)) (fderiv ℝ T q (0,1)) =
    (σ*movedArea Ψ i q) • movedNormal Ψ i q

theorem Oriented.sq {T : AnglePoint → Space} (o : Oriented Ψ i T σ) : σ * σ = 1 := by
  rw [← pow_two,← sq_abs,o.1,one_pow]

theorem Oriented.nz {T : AnglePoint → Space} (o : Oriented Ψ i T σ) : σ ≠ 0 := by
  have h := o.sq
  exact fun z => by simp [z] at h

private theorem triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem transform (L : Space →L[ℝ] Space) (u v w : Space) :
    ⟪cross (L u) (L v), L w⟫ = L.det * ⟪cross u v,w⟫ := by
  let A : Space →L[ℝ] Space :=
    (EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v +
    (EuclideanSpace.proj 2).smulRight w
  have h : (L.comp A).det = L.det * A.det := LinearMap.det_comp L.toLinearMap A.toLinearMap
  rw [triple,triple A] at h
  simpa [A,coordVec] using h

/-- No compatibility of the orientations of the two reference charts
is presumed. Each chart keeps its own sign under the regular deformation. -/
theorem oriented (r : RegularMove Ψ) (i : CurvedFace)
    {T : AnglePoint → Space} (m : movedPoint Ψ i = T) : ∃ σ, Oriented Ψ i T σ := by
  obtain ⟨σ,one,ori⟩ := i.flux_orientation
  subst T
  refine ⟨σ,one,fun q => ?_⟩
  let J := fderiv ℝ Ψ (i.toTestFace.map q)
  have dk : fderiv ℝ (movedPoint Ψ i) q = J.comp (fderiv ℝ i.toTestFace.map q) :=
    fderiv_comp q (r.smooth.differentiable (by norm_num) _) (i.ak q trivial).differentiableAt
  apply ext_inner_right ℝ
  intro v
  have rot := transform J (fderiv ℝ i.toTestFace.map q (1,0))
    (fderiv ℝ i.toTestFace.map q (0,1)) (J.inverse v)
  rw [(r.invert _).self_apply_inverse,ori,real_inner_smul_left] at rot
  rw [dk,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rot,real_inner_smul_left,
    ← real_inner_comm (movedNormal Ψ i q) v,mul_assoc σ (movedArea Ψ i q),
    ← r.flux_eq i (fun _ => v), SmoothBoundary.flux,fluxPull,real_inner_smul_left,
    real_inner_comm _ (i.N q)]
  unfold J
  ring

/-- The canonical longitudinal one-form pairs with the longitude
of any of the immersed corrected faces. No radius sign is required. -/
theorem longitude (e : EmbeddedTorus R z) (q : AnglePoint) :
    torusForm longitudeField R z q = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  let a : Space → ℝ := fun x => x 0
  let b : Space → ℝ := fun x => x 1
  let r : AnglePoint → ℝ := fun y => R y.1 y.2
  let K := torusMap R z
  have da : ContDiff ℝ 1 a := (contDiff_piLp 2).mp (contDiff_id (E := Space)) 0
  have db : ContDiff ℝ 1 b := (contDiff_piLp 2).mp (contDiff_id (E := Space)) 1
  have dr : DifferentiableAt ℝ r q := e.contDiff_R.differentiable (by norm_num) q
  have dk : DifferentiableAt ℝ K q :=
    e.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) q
  have ds : HasFDerivAt (fun u : AnglePoint => u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have x := ((da.differentiable one_ne_zero _).hasFDerivAt.comp q dk.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.cos)
  have y := ((db.differentiable one_ne_zero _).hasFDerivAt.comp q dk.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.sin)
  apply ContinuousLinearMap.ext
  intro v
  have E := DFunLike.congr_fun x v
  have F := DFunLike.congr_fun y v
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul] at E F
  change ⟪Persist.angularField a b (K q), fderiv ℝ K q v⟫ = v.2
  simp only [Persist.angularField,real_inner_smul_left,inner_sub_left,inner_gradient_left,E,F]
  rw [show a (K q) = r q * cos q.2 from rfl,show b (K q) = r q * sin q.2 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl]
  have nz : (r q * cos q.2)^2 + (r q * sin q.2)^2 ≠ 0 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    exact pow_ne_zero 2 (surface_axial e q)
  rw [← div_eq_inv_mul,div_eq_iff nz]
  ring

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
