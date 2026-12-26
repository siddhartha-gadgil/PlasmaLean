/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonMass

/-! # The vector Green identity for a current sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow Vacuum Fields.QSRank
open scoped RealInnerProductSpace

def tensor (B K : Space → Space) (v x : Space) :=
  ⟪K x,v⟫ • B x - (⟪K x,B x⟫ • v - ⟪B x,v⟫ • K x)

theorem tensor_reg {B K : Space → Space} (cb : ContDiff ℝ 1 B)
    (ck : ContDiff ℝ 1 K) (v : Space) : ContDiff ℝ 1 (tensor B K v) :=
  ((ck.inner ℝ contDiff_const).smul cb).sub
    (((ck.inner ℝ cb).smul contDiff_const).sub ((cb.inner ℝ contDiff_const).smul ck))

theorem tensor_div {B K : Space → Space} {x : Space} (db : DifferentiableAt ℝ B x)
    (dk : DifferentiableAt ℝ K x) (hb : fieldCurl B x = 0) (hk : fieldCurl K x = 0)
    (hz : fieldDiv B x = 0) (v : Space) :
    fieldDiv (tensor B K v) x = ⟪B x,v⟫ * fieldDiv K x := by
  have dc : DifferentiableAt ℝ (fun _ : Space => v) x := differentiableAt_const _
  have diff {f g : Space → Space} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
      fieldDiv (fun t => f t - g t) x = fieldDiv f x - fieldDiv g x := by
    change fieldDiv (f - g) x = _
    rw [fieldDiv,fderiv_sub a b,divOp_sub]
    rfl
  have z : fieldDiv (fun _ => v) x = 0 := by simp [fieldDiv,divOp]
  unfold tensor
  erw [diff ((dk.inner ℝ dc).smul db) (((dk.inner ℝ db).smul dc).sub ((db.inner ℝ dc).smul dk)),
    diff ((dk.inner ℝ db).smul dc) ((db.inner ℝ dc).smul dk),
    fieldDiv_smul (dk.inner ℝ dc) db,fieldDiv_smul (dk.inner ℝ db) dc,
    fieldDiv_smul (db.inner ℝ dc) dk,hz,z]
  simp only [QSRank.along,fderiv_inner_apply ℝ dk dc,fderiv_inner_apply ℝ dk db,
    fderiv_inner_apply ℝ db dc,fderiv_const_apply,zero_apply,inner_zero_right]
  rw [inner_apply_symm_of_curlOp_eq_zero hk (B x) v,
    inner_apply_symm_of_curlOp_eq_zero hb (K x) v,real_inner_comm (K x) (fderiv ℝ B x v)]
  ring

end PlasmaLean.Circular.CoilControl.Newtonian
