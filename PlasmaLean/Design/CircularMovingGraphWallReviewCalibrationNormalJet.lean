/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationPullTrace

/-! # Determining the missing normal derivative from the two vacuum equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

variable {Y T : Space → Space}

structure VacuumJet (Y : Space → Space) (x : Space) : Prop where
  c : ContDiffAt ℝ 1 Y x
  curl : fieldCurl Y x = 0
  div : fieldDiv Y x = 0

def offset (T : Space → Space) (d : Space → ℝ) (x : Space) :=
  (fderiv ℝ T x).adjoint (gradient d x) - fderiv ℝ T x (gradient d x) -
    fieldDiv T x • gradient d x

theorem VacuumJet.offset_zero (q : VacuumJet Y x) (d : Space → ℝ) : offset Y d x = 0 := by
  rw [offset,q.div,zero_smul,sub_zero,sub_eq_zero]
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm,
    inner_apply_symm_of_curlOp_eq_zero q.curl]

theorem Retraction.diff (a : Retraction U B X d x) (p : VacuumJet Y x)
    (t : ContDiffAt ℝ 1 T x) (m : EqOn Y T U) :
    fderiv ℝ Y x - fderiv ℝ T x = (fderiv ℝ d x).smulRight (offset T d x) := by
  let n := gradient d x
  let L := fderiv ℝ Y x - fderiv ℝ T x
  have e : Y ∘ X =ᶠ[𝓝 x] T ∘ X := a.onto.mono fun _ u => m u
  have z := e.fderiv_eq (𝕜 := ℝ)
  have c := a.c.differentiableAt (by norm_num)
  rw [fderiv_comp _ (show DifferentiableAt ℝ Y (X x) by
          rw [a.on]; exact p.c.differentiableAt one_ne_zero) c,
      fderiv_comp _ (show DifferentiableAt ℝ T (X x) by
          rw [a.on]; exact t.differentiableAt one_ne_zero) c,a.on] at z
  have rank (v : Space) : L v = ⟪v,n⟫ • L n := by
    have g : L (fderiv ℝ X x v) = 0 :=
      sub_eq_zero.mpr (congrArg (fun f : Space →L[ℝ] Space => f v) z)
    rw [a.plane,map_sub,map_smul] at g
    exact sub_eq_zero.mp g
  have form : L = (innerSL ℝ n).smulRight (L n) := by
    ext1 v
    rw [rank v,real_inner_comm n v]
    rfl
  have tr : ⟪n,L n⟫ = -fieldDiv T x := by
    have k : divOp ((innerSL ℝ n).smulRight (L n)) = ⟪n,L n⟫ := by
      simp [divOp,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]
    rw [← k,← form,show divOp L = fieldDiv Y x - fieldDiv T x from divOp_sub _ _,p.div,zero_sub]
  have off : L n = offset T d x := by
    apply ext_inner_right ℝ
    intro v
    have j : ⟪L n,v⟫ + ⟪fderiv ℝ T x n,v⟫ =
        ⟪L v,n⟫ + ⟪fderiv ℝ T x v,n⟫ := by
      rw [← inner_add_left,← inner_add_left]
      have r (u : Space) : L u + fderiv ℝ T x u = fderiv ℝ Y x u := sub_add_cancel _ _
      rw [r,r]
      exact inner_apply_symm_of_curlOp_eq_zero p.curl _ _
    rw [rank v,real_inner_smul_left,real_inner_comm n (L n),tr] at j
    change ⟪L n,v⟫ = ⟪(fderiv ℝ T x).adjoint n - fderiv ℝ T x n - fieldDiv T x • n,v⟫
    rw [inner_sub_left,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
        real_inner_smul_left,real_inner_comm v n,real_inner_comm (fderiv ℝ T x v) n]
    linarith only [j]
  change L = _
  rw [form,off]
  exact congrArg (fun z : Space →L[ℝ] ℝ => z.smulRight (offset T d x))
    (ContinuousLinearMap.ext fun v => (show ⟪gradient d x,v⟫ = _ from inner_gradient_left))

theorem Retraction.match_jet (a : Retraction U B X d x)
    (p : VacuumJet Y x) (t : VacuumJet T x) (m : EqOn Y T U) :
    fderiv ℝ Y x = fderiv ℝ T x := by
  rw [← sub_eq_zero,a.diff p t.c m,t.offset_zero]
  ext; simp

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
