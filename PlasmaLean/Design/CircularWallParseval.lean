/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrthogonal

/-! # Finite Parseval identity on an angular face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

def facePoly (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (z : Plane) :=
  ∑ k ∈ S, a k * faceWave k z

def faceCost (F : Plane → ℂ) := (faceMean (fun z => ((‖F z‖^2:ℝ):ℂ))).re

theorem faceMean_sum {ι : Type*} (S : Finset ι) (F : ι → Plane → ℂ)
    (cf : ∀ k, Continuous (F k)) :
    faceMean (fun z => ∑ k ∈ S, F k z) = ∑ k ∈ S, faceMean (F k) := by
  have h (x : ℝ) : (∫ y in (0:ℝ)..2*π, ∑ k ∈ S, F k (x,y)) =
      ∑ k ∈ S, ∫ y in (0:ℝ)..2*π, F k (x,y) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (show Continuous (fun y : ℝ => F k (x,y)) by fun_prop).intervalIntegrable ..)]
  have c (k : ι) : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, F k (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cf k
  unfold faceMean
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (c k).intervalIntegrable ..),
    Finset.mul_sum]

theorem faceMean_mul (c : ℂ) (F : Plane → ℂ) :
    faceMean (fun z => c * F z) = c * faceMean F := by
  simp only [faceMean,intervalIntegral.integral_const_mul]
  ring

theorem face_pair (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) :
    faceMean (fun z => facePoly S a z * conj (facePoly S b z)) =
      ∑ k ∈ S, a k * conj (b k) := by
  let F := fun (k l : ℤ × ℤ) (z : Plane) =>
    (a k * conj (b l)) * (faceWave k z * conj (faceWave l z))
  have cw (k) : Continuous (faceWave k) := by
    unfold faceWave wave embedPoint
    fun_prop
  have cf (k l) : Continuous (F k l) := by unfold F; fun_prop
  have eq (z) : facePoly S a z * conj (facePoly S b z) =
      ∑ k ∈ S, ∑ l ∈ S, F k l z := by
    simp only [facePoly,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold F
    ring
  simp_rw [eq]
  rw [faceMean_sum S (fun k z => ∑ l ∈ S, F k l z) (fun k => by fun_prop)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [faceMean_sum S (F k) (cf k)]
  simp [F,faceMean_mul,face_orthogonal,hk]

theorem face_parseval (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    faceCost (facePoly S a) = ∑ k ∈ S, ‖a k‖^2 := by
  have eq (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.sq_norm]
  unfold faceCost
  simp only [eq,face_pair]
  simp only [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_sum,
    Complex.ofReal_re]

end PlasmaLean.Circular.Construction.Flow.Persist
