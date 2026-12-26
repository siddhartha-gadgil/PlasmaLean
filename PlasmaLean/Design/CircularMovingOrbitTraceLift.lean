/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitRecovery
public import PlasmaLean.Design.CircularMovingGraphTransportGradient

/-! # Identifying angular trace coefficients by localized curl tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}

def tangentValue (i : CurvedFace) (e : Plane) (W : Space → Space) (q : Plane) :=
  ⟪W (i.toTestFace.map q),fderiv ℝ i.toTestFace.map q e⟫

theorem tangentValue_cont (c : Continuous W) : Continuous (tangentValue i e W) :=
  (c.comp i.ak.continuous).inner (i.ak.fderiv.continuous.clm_apply continuous_const)

private theorem deriv_descends (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) :
    fderiv ℝ i.toTestFace.map p = fderiv ℝ i.toTestFace.map q := by
  obtain ⟨m,n,rfl⟩ := i.emb.injective p q h
  have r (p) : i.toTestFace.map (p+(2*π*m,2*π*n)) = i.toTestFace.map p :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ p m n
  rw [← fderiv_comp_add_right,funext r]

theorem tangentValue_periodic : Periodic (tangentValue i e W) := by
  have d (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) :
      tangentValue i e W p = tangentValue i e W q := by
    rw [tangentValue,tangentValue,h,deriv_descends p q h]
  constructor
  · intro x y
    exact d _ _ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
  · intro x y
    exact d _ _ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))

private theorem load_test (k : FaceMode) :
    ∃ g : Label, ContDiff ℝ 2 g ∧ Periodic g ∧ ∀ y : Label, Continuous y →
      (∫ q, g q * y q ∂cellMeasure) = realLoad y k := by
  obtain ⟨n,hn⟩ := mem_square k
  let z : FaceMode → ℝ := Pi.single k 1
  have c : ContDiff ℝ 2 (realPoly (square n) z) :=
    facePoly_real_smooth _ _
  refine ⟨_,c,facePoly_real_periodic _ _,fun y cy => ?_⟩
  change (∫ q, (realPoly (square n) z * y) q ∂cellMeasure) = _
  rw [← cell_eq (c.continuous.mul cy)]
  change SmoothBoundary.cell (fun q => realPoly (square n) z q * y q) = _
  rw [realLoad_cell (square_symm n) z cy,Finset.sum_eq_single_of_mem k hn]
  · simp [z]
  intro l _ ne
  simp [z,ne]

theorem angular_lift (op : IsOpen Ω) (inc : range i.toTestFace.map ⊆ Ω)
    (e : Plane) (k : FaceMode) :
    ∃ A : Space → Space, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧ tsupport A ⊆ Ω ∧
      ∀ W : Space → Space, Continuous W → faceCurl i W A = realLoad (tangentValue i e W) k := by
  obtain ⟨g,cg,pg,m⟩ := load_test k
  let u := fun q => (g q * (i.area q)⁻¹) • fderiv ℝ i.toTestFace.map q e
  have cu : ContDiff ℝ 2 u := (cg.mul i.inv_area_smooth).smul
    (i.ak.fderiv.contDiff.clm_apply contDiff_const)
  have ca := (crossBilinear.contDiff.comp cu).clm_apply i.normal_analytic.contDiff
  have per (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) :
      cross (u p) (i.N p) = cross (u q) (i.N q) := by
    simp only [u,normal_descends i p q h,i.descends pg.first pg.second p q h,
      i.descends i.area_periodic.first i.area_periodic.second p q h,deriv_descends p q h]
  obtain ⟨A,c,kA,d,a⟩ := i.trace_order_aux (n := 2) ca per op.isClosed_compl
    (disjoint_left.mpr fun _ n p => n (inc p))
  refine ⟨A,c,kA,fun _ p => Classical.byContradiction fun n => disjoint_left.mp d n p,
    fun W cw => ?_⟩
  have triple (u t w n : Space) :
      ⟪cross (cross u t) w,n⟫ = ⟪t,n⟫ * ⟪w,u⟫ - ⟪u,n⟫ * ⟪w,t⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [← m _ (tangentValue_cont cw)]
  apply integral_congr_ae
  filter_upwards with q
  change i.area q * ⟪cross (A (i.toTestFace.map q)) (W (i.toTestFace.map q)), i.N q⟫ = _
  have ae : i.area q ≠ 0 := (jac_positive i.toClockFace q).ne'
  rw [a]
  change i.area q * ⟪cross (cross (u q) (i.N q)) (W (i.toTestFace.map q)),i.N q⟫ = _
  rw [triple,real_inner_self_eq_norm_sq,i.unit]
  simp only [u,tangentValue,real_inner_smul_left,real_inner_smul_right,i.normal]
  field_simp
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
