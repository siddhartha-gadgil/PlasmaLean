/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayKernel

/-! # Pointwise cancellation of the Hessian in the symmetric correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ : Space → ℝ}

theorem derivative_first (d : ContDiff ℝ ∞ ψ) (y b h v : Space) :
    fderiv ℝ (fun x => weight ψ y x * ⟪y-x,v⟫) b h =
      (4 * fderiv ℝ ψ b h - fderiv ℝ (fderiv ℝ ψ) b h (y-b)) * ⟪y-b,v⟫ -
        weight ψ y b * ⟪h,v⟫ := by
  have a := ((smooth_weight d y).differentiable (by simp) b).hasFDerivAt
  have e := ((hasFDerivAt_id (𝕜 := ℝ) b).const_sub y).inner ℝ
    (hasFDerivAt_const v b)
  have r : HasFDerivAt (fun x => weight ψ y x * ⟪y-x,v⟫) _ b := a.mul e
  rw [r.fderiv]
  simp [fderivInnerCLM_apply,derivative_weight d]
  ring

theorem derivative_pair (d : ContDiff ℝ ∞ ψ) (F y b h v : Space) :
    fderiv ℝ (fun x => pair ψ F y x v) b h =
      (4 * fderiv ℝ ψ b h - fderiv ℝ (fderiv ℝ ψ) b h (y-b)) * ⟪F,v⟫ +
      fderiv ℝ (fderiv ℝ ψ) b h F * ⟪y-b,v⟫ - fderiv ℝ ψ b F * ⟪h,v⟫ := by
  have a := ((smooth_weight d y).differentiable (by simp) b).hasFDerivAt
  have dd : ContDiff ℝ ∞ (fderiv ℝ ψ) := d.fderiv_right (by simp)
  have c := (dd.differentiable (by simp) b).hasFDerivAt.clm_apply (hasFDerivAt_const F b)
  have e := ((hasFDerivAt_id (𝕜 := ℝ) b).const_sub y).inner ℝ
    (hasFDerivAt_const v b)
  have r : HasFDerivAt (fun x => pair ψ F y x v) _ b :=
    (a.mul (hasFDerivAt_const ⟪F,v⟫ b)).add (c.mul e)
  rw [r.fderiv]
  simp [fderivInnerCLM_apply,derivative_weight d]
  ring

theorem split_div {A B : Space → ℝ} {x : Space} (a : DifferentiableAt ℝ A x)
    (b : DifferentiableAt ℝ B x) (F y : Space) :
    fieldDiv (fun z => A z • F + B z • (y-z)) x =
      fderiv ℝ A x F + fderiv ℝ B x (y-x) - 3 * B x := by
  have u : DifferentiableAt ℝ (fun z => y-z) x := (differentiableAt_const y).sub differentiableAt_id
  have d : fieldDiv (fun z => y-z) x = -3 := by
    rw [fieldDiv,fderiv_const_sub]
    simp [divOp,coordVec]
  have t : fieldDiv (fun _ => F) x = 0 := by simp [fieldDiv,divOp]
  have l : DifferentiableAt ℝ (fun z => A z • F) x := a.smul (differentiableAt_const F)
  have r : DifferentiableAt ℝ (fun z => B z • (y-z)) x := b.smul u
  have eq : fieldDiv (fun z => A z • F + B z • (y-z)) x =
      fieldDiv (fun z => A z • F) x + fieldDiv (fun z => B z • (y-z)) x := by
    rw [fieldDiv,fderiv_fun_add l r,fieldDiv,fieldDiv]
    simp [divOp,Finset.sum_add_distrib]
  rw [eq,fieldDiv_smul a (differentiableAt_const F),fieldDiv_smul b u,d,t]
  unfold along
  ring

/-- The derivative is first order in the scalar primitive. The symmetry
of the Hessian eliminates the remaining mixed derivative. -/
theorem row_div (d : ContDiff ℝ ∞ ψ) (F y b v : Space) :
    fieldDiv (fun x => row ψ F y x v) b =
      (3 * scalar ψ y b - fderiv ℝ (scalar ψ y) b (y-b)) * ⟪F,v⟫ := by
  have a : DifferentiableAt ℝ (fun x => weight ψ y x * ⟪y-x,v⟫) b :=
    ((smooth_weight d y).differentiable (by simp) b).mul
      (((differentiableAt_const y).sub differentiableAt_id).inner ℝ (differentiableAt_const v))
  have p := (smooth_pair d F y v).differentiable (by simp) b
  have s : IsSymmSndFDerivAt ℝ ψ b := d.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold row
  rw [split_div a p,derivative_first d,derivative_pair d,derivative_scalar d,s F (y-b)]
  unfold pair scalar weight
  ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
