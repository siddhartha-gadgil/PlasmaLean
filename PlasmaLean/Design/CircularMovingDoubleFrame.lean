/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNeumannPressure

/-! # Continuous oriented dipole frames on a curved face -/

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

open PhaseData


private theorem cross_normal (a b : Space) :
    cross a (cross b a) = ⟪a,a⟫ • b - ⟪a,b⟫ • a := by
  rw [PiLp.inner_apply a a]
  ext i
  fin_cases i <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

private theorem independent_cross {a b : Space} (h : cross a b ≠ 0) :
    LinearIndependent ℝ ![a,b] := by
  change crossBilinear a b ≠ 0 at h
  apply linearIndependent_fin2.mpr
  constructor
  · change b ≠ 0
    exact fun he => h (by rw [he,map_zero])
  · intro r e
    change r • b = a at e
    have z : crossBilinear b b = 0 := by
      rw [crossBilinear_apply]
      ext j
      fin_cases j <;> simp [cross,crossProduct,mul_comm]
    exact h (by rw [← e,map_smul,smul_apply,z,smul_zero])

theorem double_frame :
    ∃ u v : Plane → Space, Continuous u ∧ Continuous v ∧
      (∀ q, LinearIndependent ℝ ![u q,v q]) ∧ ∀ q, cross (u q) (v q) = i.area q • i.N q := by
  let u := fun q => fderiv ℝ i.toTestFace.map q (1,0)
  let v := fun q => (i.area q / ‖u q‖^2) • crossBilinear (i.N q) (u q)
  have cu : Continuous u := i.ak.fderiv.continuous.clm_apply continuous_const
  have nz (q : Plane) : ‖u q‖^2 ≠ 0 := by
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun e => ?_)
    have h : ((1,0) : Plane) = 0 := i.emb.immersion q (e.trans (map_zero _).symm)
    simp at h
  have cv : Continuous v := ((jac_cont i.toClockFace).div (cu.norm.pow 2) nz).smul
    ((crossBilinear.continuous.comp i.cn).clm_apply cu)
  have eq (q) : cross (u q) (v q) = i.area q • i.N q := by
    have orth : ⟪u q,i.N q⟫ = 0 := i.normal q _
    change crossBilinear (u q) ((i.area q / ‖u q‖^2) • crossBilinear (i.N q) (u q)) = _
    rw [map_smul,crossBilinear_apply,crossBilinear_apply,cross_normal,orth,zero_smul,sub_zero,
      real_inner_self_eq_norm_sq,smul_smul,div_mul_cancel₀ _ (nz q)]
  refine ⟨u,v,cu,cv,fun q => independent_cross ?_,eq⟩
  rw [eq]
  exact smul_ne_zero (jac_positive i.toClockFace q).ne' (fun h => by
    have e := i.unit q
    simp [h] at e)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
