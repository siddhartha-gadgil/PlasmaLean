/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellPrimitive

/-! # Differential identities for spatial gradients of spacetime tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

open Vacuum
variable {φ ψ : ℝ × Space → ℝ}

def gradMap : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] Space :=
  ((InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap :
    (Space →L[ℝ] ℝ) →L[ℝ] Space).comp ((ContinuousLinearMap.inr ℝ ℝ Space).precomp ℝ)

def grad (ψ : ℝ × Space → ℝ) := gradMap ∘ fderiv ℝ ψ

theorem grad_pair (ψ : ℝ × Space → ℝ) (x : ℝ × Space) (v : Space) :
    ⟪v,grad ψ x⟫ = fderiv ℝ ψ x (0,v) := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply (y := (fderiv ℝ ψ x).comp (ContinuousLinearMap.inr ℝ ℝ Space))

theorem grad_slice (c : ContDiff ℝ 1 ψ) (s : ℝ) :
    (fun x => grad ψ (s,x)) = gradient (fun x => ψ (s,x)) := by
  funext x
  apply ext_inner_left ℝ
  intro v
  rw [grad_pair,real_inner_comm,inner_gradient_left,space_deriv c]

theorem grad_cont (c : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (grad ψ) :=
  gradMap.contDiff.comp (c.fderiv_right (by norm_num))

theorem grad_k (k : HasCompactSupport ψ) : HasCompactSupport (grad ψ) :=
  (k.fderiv ℝ).comp_left (map_zero gradMap)

theorem curl_free (c : ContDiff ℝ 2 ψ) (s : ℝ) (x : Space) :
    fieldCurl (fun y => grad ψ (s,y)) x = 0 := by
  have k : ContDiff ℝ 2 (fun y => ψ (s,y)) := c.comp₂ contDiff_const contDiff_id
  rw [grad_slice (c.of_le (by norm_num))]
  exact (gradient_test k).2 x

theorem dt_smooth (c : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (dt ψ) :=
  (c.fderiv_right (by norm_num) : ContDiff ℝ 1 (fderiv ℝ ψ)).clm_apply contDiff_const

theorem commute (c : ContDiff ℝ 2 ψ) (x : ℝ × Space) :
    dt (grad ψ) x = grad (dt ψ) x := by
  let a : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  have m : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (c.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero x
  apply ext_inner_left ℝ
  intro v
  rw [grad_pair,dt,grad,fderiv_comp _ gradMap.differentiableAt m,gradMap.fderiv,
    ContinuousLinearMap.comp_apply]
  change ⟪v,gradMap _⟫ = fderiv ℝ (a ∘ fderiv ℝ ψ) x (0,v)
  rw [fderiv_comp _ a.differentiableAt m,a.fderiv,ContinuousLinearMap.comp_apply,real_inner_comm]
  have sym := c.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  exact (InnerProductSpace.toDual_symm_apply
    (y := ((fderiv ℝ (fderiv ℝ ψ) x) (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ Space))).trans
    (sym (1,0) (0,v))

theorem commute_slice (c : ContDiff ℝ 2 ψ) (d : ContDiff ℝ 1 φ) (s : ℝ)
    (h : ∀ x, dt ψ (s,x) = φ (s,x)) (x : Space) : dt (grad ψ) (s,x) = grad φ (s,x) := by
  have m := grad_slice (dt_smooth c) s
  rw [funext h,← grad_slice d] at m
  exact (commute c _).trans (congrFun m x)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
