/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFacePotential
public import PlasmaLean.Design.CircularWallAngularForm

/-! # A common longitude field in the annular region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

def longitudeField := Persist.angularField (fun x => x 0) (fun x => x 1)

theorem longitude_closed : ClosedTest domain longitudeField := by
  apply angular_closed
  · exact (contDiff_piLp 2).mp (contDiff_id (E := Space)) 0
  · exact (contDiff_piLp 2).mp (contDiff_id (E := Space)) 1
  · exact fun _ h => h

theorem longitude_pull (pos : ∀ x y, 0 < i.R x y) (q : Plane) :
    torusForm longitudeField i.R i.z q = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  let a : Space → ℝ := fun x => x 0
  let b : Space → ℝ := fun x => x 1
  let R : Plane → ℝ := fun z => i.R z.1 z.2
  let K := i.toTestFace.map
  have da : ContDiff ℝ 1 a := (contDiff_piLp 2).mp (contDiff_id (E := Space)) 0
  have db : ContDiff ℝ 1 b := (contDiff_piLp 2).mp (contDiff_id (E := Space)) 1
  have dr : DifferentiableAt ℝ R q := i.periodic_c2.contDiff_R.differentiable (by norm_num) q
  have dk : DifferentiableAt ℝ K q := (i.ak q trivial).differentiableAt
  have ds : HasFDerivAt (fun z : Plane => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have e := ((da.differentiable one_ne_zero _).hasFDerivAt.comp q dk.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.cos)
  have f := ((db.differentiable one_ne_zero _).hasFDerivAt.comp q dk.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.sin)
  apply ContinuousLinearMap.ext
  intro v
  have E := DFunLike.congr_fun e v
  have F := DFunLike.congr_fun f v
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul] at E F
  change ⟪Persist.angularField a b (K q), fderiv ℝ K q v⟫ = v.2
  simp only [Persist.angularField,real_inner_smul_left,inner_sub_left,inner_gradient_left,E,F]
  rw [show a (K q) = R q * cos q.2 from rfl,show b (K q) = R q * sin q.2 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl]
  have nz : (R q * cos q.2)^2 + (R q * sin q.2)^2 ≠ 0 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    exact pow_ne_zero 2 (pos _ _).ne'
  rw [← div_eq_inv_mul,div_eq_iff nz]
  ring

theorem longitude_correction (pos : ∀ x y, 0 < i.R x y)
    {φ : Space → ℝ} (reg : ∀ q, ContDiffAt ℝ 1 φ (i.toTestFace.map q)) :
    let v := φ ∘ i.toTestFace.map
    ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧
      (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      ∀ q, torusForm (longitudeField + gradient φ) i.R i.z q = longitudeControl v q := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun q => (reg q).comp q (i.ak q trivial).contDiffAt,?_,?_,?_⟩
  · intro x y
    exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
  · intro x y
    exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  intro q
  have diff : ∀ p ∈ range i.toTestFace.map, DifferentiableAt ℝ φ p := by
    rintro _ ⟨p,rfl⟩
    exact (reg p).differentiableAt one_ne_zero
  rw [longitudeControl,← i.pull_gradient φ diff q,← i.longitude_pull pos q]
  apply ContinuousLinearMap.ext
  intro v
  simp only [torusForm,ContinuousLinearMap.comp_apply,Pi.add_apply,add_apply,innerSL_apply_apply,
    inner_add_left]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
