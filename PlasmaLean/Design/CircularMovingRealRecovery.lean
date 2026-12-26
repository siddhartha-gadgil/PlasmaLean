/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealTrials

/-! # Exact recovery of real Fourier coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

variable {S : Finset FaceMode}

theorem loadCoeff_realPoly (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) (k : FaceMode) :
    loadCoeff (realPoly S z) k = if k ∈ S then realCoeff z k else 0 := by
  let F := fun (l : FaceMode) (q : Plane) =>
    realCoeff z l * (faceWave l q * conj (faceWave k q))
  have c (l) : Continuous (F l) :=
    continuous_const.mul ((faceWave_diff l).continuous.mul (faceWave_diff k).continuous.star)
  have e (q) : (realPoly S z q : ℂ) * conj (faceWave k q) = ∑ l ∈ S, F l q := by
    rw [← realPoly_eq sym,facePoly,Finset.sum_mul]
    simp only [F,mul_assoc]
  unfold loadCoeff
  simp_rw [e]
  rw [faceMean_sum S F c]
  simp [F,faceMean_mul,face_orthogonal]

theorem realLoad_realPoly (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) (k : FaceMode) :
    realLoad (realPoly S z) k = if k ∈ S then (2*π)^2 * z k else 0 := by
  unfold realLoad
  rw [loadCoeff_realPoly sym]
  split <;> simp [realCoeff_apply]
  ring

theorem realPoly_eq_iff (sym : ∀ k ∈ S, -k ∈ S) (z w : FaceMode → ℝ) :
    realPoly S z = realPoly S w ↔ ∀ k ∈ S, z k = w k := by
  constructor
  · intro eq k hk
    have h := congrArg (fun f => realLoad f k) eq
    simp only [realLoad_realPoly sym,ite_eq_left hk] at h
    exact mul_left_cancel₀ (sq_pos_of_pos two_pi_pos).ne' h
  intro e
  funext q
  rw [realPoly_apply,realPoly_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [realCoeff_apply,realCoeff_apply,e k hk,e (-k) (sym k hk)]

theorem realPoly_injOn (sym : ∀ k ∈ S, -k ∈ S) :
    InjOn (realPoly S) {z : FaceMode → ℝ | ∀ k ∉ S, z k = 0} := by
  intro z hz w hw eq
  funext k
  by_cases hk : k ∈ S
  · exact (realPoly_eq_iff sym z w).mp eq k hk
  exact (hz k hk).trans (hw k hk).symm

namespace Frequency

def recover (S : Finset FaceMode) (h k : Label) (j : TwoFaces S) :=
  realLoad (if j.1 then k else h) j.2.val / (2*π)^2

theorem recover_realPoly (sym : ∀ k ∈ S, -k ∈ S) (z : TwoFaces S → ℝ) :
    recover S (realPoly S (onFace z false)) (realPoly S (onFace z true)) = z := by
  funext j
  rcases j with ⟨b,k,hk⟩
  cases b <;> simp [recover,realLoad_realPoly sym,hk,onFace]

theorem recover_build {X : Type*} (sym : ∀ k ∈ S, -k ∈ S)
    {build : (TwoFaces S → ℝ) → X} {h k : X → Label}
    (repr : ∀ z, h (build z) = realPoly S (onFace z false) ∧
      k (build z) = realPoly S (onFace z true)) :
    Function.LeftInverse (fun x => recover S (h x) (k x)) build := by
  intro z
  simp only [(repr z).1,(repr z).2,recover_realPoly sym]

theorem recover_expansion {X : Type*} [AddCommGroup X] [Module ℝ X]
    (sym : ∀ k ∈ S, -k ∈ S) {build : (TwoFaces S → ℝ) →ₗ[ℝ] X} {h k : X → Label}
    (repr : ∀ z, h (build z) = realPoly S (onFace z false) ∧
      k (build z) = realPoly S (onFace z true)) (x : X) (hx : x ∈ LinearMap.range build) :
    build (recover S (h x) (k x)) = x := by
  obtain ⟨z,rfl⟩ := hx
  exact congrArg build (recover_build sym repr z)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
