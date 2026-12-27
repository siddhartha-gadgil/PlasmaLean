/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlope
public import PlasmaLean.Design.CircularMovingFaceMiddle

/-! # Two-sided pressure cancellation at a closed interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath

variable {V B : Space → Space} {D : Set Space}
variable {X Y : Space → Space} {x n : Space} {K N : Map3} {p q : ℝ}

theorem endFlux_normal (dv : DifferentiableAt ℝ V x) (db : DifferentiableAt ℝ B x)
    (curl : fieldCurl B x = 0) (tan : ⟪B x,n⟫ = 0) (p : ℝ) :
    ⟪endFlux V B p x,n⟫ =
      -⟪V x,n⟫ * ⟪fderiv ℝ B x (V x),B x⟫ - total B p x * ⟪volumeFlux V x,n⟫ := by
  have triple (a b w n : Space) :
      ⟪cross (cross a b) w,n⟫ = ⟪b,n⟫ * ⟪w,a⟫ - ⟪a,n⟫ * ⟪w,b⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [endFlux,slope,secondFlux,inner_sub_left,inner_add_left,triple,triple,tan,
    contraction_gradient db dv curl,inner_add_left,inner_add_left,real_inner_smul_left,transpose]
  ring

private theorem diff_total (db : DifferentiableAt ℝ B x) : DifferentiableAt ℝ (total B 0) x := by
  unfold total
  simp only [add_zero,div_eq_mul_inv]
  exact (db.inner ℝ db).mul_const _

theorem pressure_rate (dx : DifferentiableAt ℝ X x) (dy : DifferentiableAt ℝ Y x) (w : Space) :
    fderiv ℝ (pressureDifference X Y) x w =
      ⟪fderiv ℝ X x w,X x⟫ - ⟪fderiv ℝ Y x w,Y x⟫ := by
  have eq : pressureDifference X Y = total X 0 - total Y 0 := by
    funext z
    simp [total,pressureDifference]
  have a : DifferentiableAt ℝ (total X 0) x :=
    diff_total dx
  have b : DifferentiableAt ℝ (total Y 0) x :=
    diff_total dy
  rw [eq,fderiv_sub a b,sub_apply,total_rate dx,total_rate dy]

theorem pressure_normal {z : Plane} (dk : DifferentiableAt ℝ K z)
    (inj : Function.Injective (fderiv ℝ K z))
    (unit : ‖n‖ = 1) (perp : ∀ w, ⟪fderiv ℝ K z w,n⟫ = 0)
    (dx : DifferentiableAt ℝ X (K z)) (dy : DifferentiableAt ℝ Y (K z))
    (bal : ∀ r, total X p (K r) = total Y q (K r)) (v : Space) :
    fderiv ℝ (pressureDifference X Y) (K z) v =
      ⟪v,n⟫ * fderiv ℝ (pressureDifference X Y) (K z) n := by
  have t : ⟪v - ⟪v,n⟫ • n,n⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  obtain ⟨w,hw⟩ := Persist.tangent_of_normal_zero inj unit perp t
  have flat : pressureDifference X Y ∘ K = fun _ => q-p := by
    funext r
    have b := bal r
    simp only [total,real_inner_self_eq_norm_sq] at b
    rw [Function.comp_apply,pressureDifference]
    linarith
  have d : DifferentiableAt ℝ (pressureDifference X Y) (K z) :=
    by
      have eq : pressureDifference X Y = total X 0 - total Y 0 := by
        funext r
        simp [total,pressureDifference]
      rw [eq]
      exact (diff_total dx).sub (diff_total dy)
  have e := fderiv_comp z d dk
  rw [flat,fderiv_const_apply] at e
  have he := DFunLike.congr_fun e w
  rw [ContinuousLinearMap.comp_apply,hw,map_sub,map_smul,
    smul_eq_mul] at he
  exact sub_eq_zero.mp he.symm

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
