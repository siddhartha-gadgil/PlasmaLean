/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTorusWall
public import PlasmaLean.Design.CircularMovingGraphMovedFrozen
public import PlasmaLean.Design.CircularMovingGraphSegmentCorrection

/-! # Transport of absorbing wall data to a displaced torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.Bath
open GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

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

variable {Ψ : Space ≃ₜ Space} {U : Set Space} (r : RegularMove Ψ)
include r

/-- Push the full chart of grazing velocities through the phase tangent map. -/
def GrazingWall.move (g : GrazingWall U) : GrazingWall (Ψ '' U) where
  wall := Ψ ∘ g.wall
  tangent p := fderiv ℝ Ψ (g.wall p.1) (g.tangent p)
  dw := (r.smooth.differentiable (by norm_num)).comp g.dw
  dt := (((r.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).comp
    (g.dw.comp differentiable_fst)).clm_apply g.dt
  chart := by
    rw [← Ψ.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨q,f,e,df,z,h,span⟩ := g.chart x hx
    have d : DifferentiableAt ℝ f (Ψ.symm (Ψ x)) := by simpa
    refine ⟨q,f ∘ Ψ.symm,by simp [e],d.comp _ (r.backward.differentiable (by norm_num) _),
      by simp [z],?_,?_⟩
    · rw [← Ψ.image_closure]
      have l := Ψ.symm.continuous.continuousAt (x := Ψ x)
      rw [ContinuousAt,Ψ.symm_apply_apply] at l
      filter_upwards [l.eventually h] with y hy
      rintro ⟨a,ha,rfl⟩
      exact hy (by simpa)
    intro v hv
    rw [fderiv_comp _ d (r.backward.differentiable (by norm_num) _),
      ContinuousLinearMap.comp_apply,r.deriv_symm,Ψ.symm_apply_apply] at hv
    obtain ⟨a,ha⟩ := span _ hv
    exact ⟨a,by rw [e,ha,(r.invert _).self_apply_inverse]⟩

variable (i : CurvedFace) (oi : i.Outward (core i.R i.z))
include oi

theorem moved_exit : ExitChart (Ψ '' core i.R i.z) (movedPoint Ψ i) wallCell := by
  have a := torus_exit i oi
  refine ⟨Ψ.isOpenMap _ a.op,(r.smooth.differentiable (by norm_num)).comp a.dk,a.measurable,?_⟩
  rw [← Ψ.image_frontier]
  exact Ψ.injective.bijOn_image.comp a.bij

theorem moved_outward : (moved_exit r i oi).Outward
    (fun q => -movedNormal Ψ i q) (movedArea Ψ i) := by
  refine ⟨fun q _ => (norm_neg _).trans (r.normal_unit i q),fun q _ => r.area_pos i q,?_,?_⟩
  · intro q _
    obtain ⟨σ,one,ori⟩ := i.flux_orientation
    let J := fderiv ℝ Ψ (i.toTestFace.map q)
    let K := movedPoint Ψ i
    have dk : fderiv ℝ K q = J.comp (fderiv ℝ i.toTestFace.map q) :=
      fderiv_comp q (r.smooth.differentiable (by norm_num) _) (i.ak q trivial).differentiableAt
    have eq : cross (fderiv ℝ K q (1,0)) (fderiv ℝ K q (0,1)) =
        (σ*movedArea Ψ i q) • movedNormal Ψ i q := by
      apply ext_inner_right ℝ
      intro v
      have rot := det_transform J (fderiv ℝ i.toTestFace.map q (1,0))
        (fderiv ℝ i.toTestFace.map q (0,1)) (J.inverse v)
      rw [(r.invert _).self_apply_inverse,ori,real_inner_smul_left] at rot
      rw [dk,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rot,real_inner_smul_left,
        ← real_inner_comm (movedNormal Ψ i q) v,mul_assoc σ (movedArea Ψ i q),
        ← r.flux_eq i (fun _ => v), SmoothBoundary.flux,fluxPull,real_inner_smul_left,
        real_inner_comm _ (i.N q)]
      unfold J
      ring
    refine ⟨-(σ*movedArea Ψ i q),?_,?_⟩
    · rw [abs_neg,abs_mul,one,one_mul,abs_of_pos (r.area_pos i q)]
    · rw [neg_smul,smul_neg,neg_neg]
      exact eq
  intro q hq
  obtain ⟨g,b,pb,dg,e,loc⟩ := (torus_outward i oi).local_eq q hq
  have pn := norm_pos_iff.mpr (r.conormal_ne i q)
  refine ⟨g ∘ Ψ.symm,b * ‖conormal Ψ i q‖,mul_pos pb pn,?_,by simp [movedPoint,e],?_⟩
  · unfold movedPoint
    have z := dg
    rw [← Ψ.symm_apply_apply (i.toTestFace.map q)] at z
    have d := z.comp (Ψ (i.toTestFace.map q)) (r.backward.differentiable (by norm_num) _).hasFDerivAt
    rw [r.deriv_symm,Ψ.symm_apply_apply] at d
    convert d using 1
    apply ContinuousLinearMap.ext
    intro v
    change b * ‖conormal Ψ i q‖ * ⟪-movedNormal Ψ i q,v⟫ = b * ⟪-i.N q,(fderiv ℝ Ψ (i.toTestFace.map q)).inverse v⟫
    rw [movedNormal,inner_neg_left,inner_neg_left,real_inner_smul_left,conormal,ContinuousLinearMap.adjoint_inner_left]
    unfold conormal at pn
    field_simp
  have l := Ψ.symm.continuous.continuousAt (x := movedPoint Ψ i q)
  rw [ContinuousAt,movedPoint,Ψ.symm_apply_apply] at l
  filter_upwards [l.eventually loc] with y hy
  rintro ⟨a,ha,rfl⟩
  exact hy (by simpa)

end Persist.Bath
end PlasmaLean.Circular.Construction.Flow
