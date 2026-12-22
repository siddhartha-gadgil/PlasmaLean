/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallArea

/-! # A periodic analytic normal to an immersed face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open scoped RealInnerProductSpace

private theorem cross_id (a b : Space) :
    ‖cross a b‖^2 = ⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫^2 ∧
      ⟪a,cross a b⟫ = 0 ∧ ⟪b,cross a b⟫ = 0 := by
  rw [← real_inner_self_eq_norm_sq]
  refine ⟨?_,?_,?_⟩ <;> simp [EuclideanSpace.real_norm_sq_eq,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem face_normal_analytic (f : ClockFace) :
    ∃ N : Map3, AnalyticOnNhd ℝ N univ ∧ (∀ z, ‖N z‖ = 1) ∧
      (∀ z v, inner ℝ (fderiv ℝ f.toTestFace.map z v) (N z) = 0) ∧
      ∀ d, (∀ q, f.toTestFace.map (q+d) = f.toTestFace.map q) → ∀ q, N (q+d) = N q := by
  let D := fderiv ℝ f.toTestFace.map
  let A := fun z => cross (D z (1,0)) (D z (0,1))
  have nz (z) : A z ≠ 0 := by
    have p : 0 < ‖A z‖^2 := (cross_id _ _).1.symm ▸ surface_gram_pos (f.emb.immersion z)
    intro e
    simp [e] at p
  refine ⟨fun z => ‖A z‖⁻¹ • A z,?_,fun z => norm_smul_inv_norm (𝕜 := ℝ) (nz z),?_,?_⟩
  · have cd : ContDiff ℝ ⊤ D := f.ak.fderiv.contDiff
    have ca : ContDiff ℝ ⊤ A :=
      (crossBilinear.contDiff.comp (cd.clm_apply (contDiff_const (c := ((1,0):Plane))))).clm_apply
        (cd.clm_apply contDiff_const)
    intro z _
    apply ContDiffAt.analyticAt
    exact ((ca.contDiffAt.norm ℝ (nz z)).inv (norm_ne_zero_iff.mpr (nz z))).smul ca.contDiffAt
  · intro z v
    have e : D z v = v.1 • D z (1,0) + v.2 • D z (0,1) := by
      rw [← map_smul,← map_smul,← map_add]
      simp
    change ⟪D z v,‖A z‖⁻¹ • A z⟫ = 0
    rw [real_inner_smul_right,e,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    simp [A,(cross_id _ _).2.1,(cross_id _ _).2.2]
  · intro d per q
    have eq : D (q+d) = D q := by
      unfold D
      rw [← fderiv_comp_add_right,funext per]
    simp [A,eq]

theorem face_normal (f : ClockFace) :
    ∃ N : Map3, Continuous N ∧ (∀ z, ‖N z‖ = 1) ∧
      (∀ z v, inner ℝ (fderiv ℝ f.toTestFace.map z v) (N z) = 0) ∧
      ∀ d, (∀ q, f.toTestFace.map (q+d) = f.toTestFace.map q) → ∀ q, N (q+d) = N q := by
  obtain ⟨N,a,h⟩ := face_normal_analytic f
  exact ⟨N,a.continuous,h⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
