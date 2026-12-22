/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallParsevalOne

/-! # Parseval for a continuous density on the full angular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open MeasureTheory

def rowMode (ρ : Plane → ℂ) (j : ℤ) (x : ℝ) := (2*(π:ℂ))⁻¹ *
  ∫ y in (0:ℝ)..2*π, ρ (x,y) * Complex.exp (Complex.I*j*y)

theorem rowMode_cont {ρ : Plane → ℂ} (c : Continuous ρ) (j : ℤ) :
    Continuous (rowMode ρ j) := by
  unfold rowMode
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem rowMode_eq (ρ : Plane → ℂ) (i j : ℤ) :
    faceMean (ρ * faceWave (i,j)) =
      (2*(π:ℂ))⁻¹ * ∫ x in (0:ℝ)..2*π, rowMode ρ j x * Complex.exp (Complex.I*i*x) := by
  unfold faceMean rowMode
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul,← mul_assoc,← sq]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Pi.mul_apply,faceWave,CoilControl.Newton.wave,phaseK_apply,embedPoint,
    mul_add,Complex.exp_add]
  ring

theorem face_full {ρ : Plane → ℂ} (c : Continuous ρ) :
    HasSum (fun k => ‖faceMean (ρ * faceWave k)‖^2) (faceCost ρ) := by
  let B := fun j x => ‖rowMode ρ j x‖^2
  let D := fun x => (2*π)⁻¹ * ∫ y in (0:ℝ)..2*π, ‖ρ (x,y)‖^2
  have h (x) : HasSum (fun j => B j x) (D x) :=
    parseval_one (f := fun y => ρ (x,y)) (by fun_prop)
  have cd : Continuous D := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (c.norm.pow 2) _ _)
  have t : HasSum (fun j => ∫ x in (0:ℝ)..2*π, B j x) (∫ x in (0:ℝ)..2*π, D x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence B
    · exact fun j => ((rowMode_cont c j).norm.pow 2).aestronglyMeasurable
    · exact fun j => Eventually.of_forall fun x _ => by simp [B]
    · exact Eventually.of_forall fun x _ => (h x).summable
    · simp_rw [(h _).tsum_eq]
      exact cd.intervalIntegrable ..
    · exact Eventually.of_forall fun x _ => h x
  let F := fun k : FaceMode => ‖faceMean (ρ * faceWave k.swap)‖^2
  have r (j : ℤ) : HasSum (fun i => F (j,i)) ((2*π)⁻¹ * ∫ x in (0:ℝ)..2*π, B j x) := by
    simp only [F,Prod.swap_prod_mk,rowMode_eq]
    exact parseval_one (rowMode_cont c j)
  have u : HasSum (fun j => ∑' i, F (j,i)) (faceCost ρ) := by
    simp_rw [(r _).tsum_eq]
    rw [faceCost_real,sq,mul_assoc]
    simpa only [D,intervalIntegral.integral_const_mul] using t.mul_left ((2*π)⁻¹)
  have sf : Summable F := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun j => (r j).summable,u.summable⟩
  apply (Equiv.prodComm ℤ ℤ).hasSum_iff.mp
  exact (sf.tsum_prod.trans u.tsum_eq) ▸ sf.hasSum

end Persist

end PlasmaLean.Circular.Construction.Flow
