/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetTensor

/-! # Curl and boundary contraction of the regularized pole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow Vacuum Fields.QSRank
open scoped RealInnerProductSpace

open SmoothBoundary

theorem pole_curl (y : Space) {r : ℝ} (pr : 0 < r) (x : Space) :
    fieldCurl (pole univ y pr).Y x = 0 := by
  let a := pole univ y pr
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have e : fderiv ℝ a.u = L ∘ a.Y :=
    funext fun z => ContinuousLinearMap.ext (a.grad z trivial)
  have cu : ContDiff ℝ 2 a.u := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv,e]
    exact ⟨a.cu.differentiable one_ne_zero,by simp,L.contDiff.comp a.cy⟩
  have grad : gradient a.u = a.Y := by
    funext z
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans (a.grad z trivial v)
  change fieldCurl a.Y x = 0
  rw [fieldCurl,← grad]
  exact QSLinear.curlOp_fderiv_gradient cu.contDiffAt

theorem boundary_tensor (B K : Space → Space) (x v n : Space)
    (h : ⟪B x,n⟫ = 0) :
    ⟪tensor B K v x,n⟫ = ⟪cross (cross n (B x)) (K x),v⟫ := by
  simp only [tensor,inner_sub_left,real_inner_smul_left,h,mul_zero]
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

end PlasmaLean.Circular.CoilControl.Newtonian
