/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPolynomialCoercivity

/-! # Real Fourier coordinates preserving every even weighted energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open CoilControl CoilControl.Newton
open scoped ComplexConjugate

/-- Pair opposite frequencies by a real-linear change of coordinates. -/
def realCoeff : (FaceMode → ℝ) →ₗ[ℝ] (FaceMode → ℂ) where
  toFun z k := ⟨(z k + z (-k))/2, (z k - z (-k))/2⟩
  map_add' z w := by
    funext k
    apply Complex.ext <;> simp <;> ring
  map_smul' c z := by
    funext k
    apply Complex.ext <;> simp <;> ring

theorem realCoeff_apply (z : FaceMode → ℝ) (k : FaceMode) :
    realCoeff z k = ⟨(z k + z (-k))/2, (z k - z (-k))/2⟩ := rfl

theorem realCoeff_neg (z : FaceMode → ℝ) (k : FaceMode) :
    realCoeff z (-k) = conj (realCoeff z k) := by
  apply Complex.ext <;> simp [realCoeff_apply] <;> ring

theorem faceWave_neg (k : FaceMode) (q : Plane) :
    faceWave (-k) q = conj (faceWave k q) := by
  have h : faceWave 0 q = 1 := by simp [faceWave,wave,phaseK_apply]
  simpa only [h,one_mul,zero_sub] using (faceWave_sub 0 k q).symm

variable {S : Finset FaceMode}

theorem sum_neg_modes {E : Type*} [AddCommMonoid E]
    (sym : ∀ k ∈ S, -k ∈ S) (f : FaceMode → E) :
    (∑ k ∈ S, f (-k)) = ∑ k ∈ S, f k :=
  Finset.sum_nbij' (fun k => -k) (fun k => -k) sym sym
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)

def realPoly (S : Finset FaceMode) : (FaceMode → ℝ) →ₗ[ℝ] Label where
  toFun z q := (facePoly S (realCoeff z) q).re
  map_add' z w := by
    funext q
    simp [facePoly,add_mul,Finset.sum_add_distrib]
  map_smul' c z := by
    funext q
    simp only [map_smul,facePoly,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum]
    simp

theorem realPoly_apply (S : Finset FaceMode) (z : FaceMode → ℝ) (q : Plane) :
    realPoly S z q = (facePoly S (realCoeff z) q).re := rfl

theorem realPoly_eq (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) (q : Plane) :
    facePoly S (realCoeff z) q = (realPoly S z q : ℂ) := by
  have h : conj (facePoly S (realCoeff z) q) = facePoly S (realCoeff z) q := by
    simpa only [facePoly,map_sum,map_mul,realCoeff_neg,faceWave_neg] using
      sum_neg_modes sym (fun k => realCoeff z k * faceWave k q)
  have b := congrArg Complex.im h
  rw [Complex.conj_im] at b
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

theorem realCoeff_mass (sym : ∀ k ∈ S, -k ∈ S) (z w : FaceMode → ℝ)
    (even : ∀ k, w (-k) = w k) :
    (∑ k ∈ S, w k * ‖realCoeff z k‖^2) = ∑ k ∈ S, w k * z k ^ 2 := by
  have h (k : FaceMode) : w k * ‖realCoeff z k‖^2 =
      (w k * z k ^ 2 + w (-k) * z (-k) ^ 2) / 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,realCoeff_apply,even]
    dsimp
    ring
  simp_rw [h]
  rw [← Finset.sum_div,Finset.sum_add_distrib,sum_neg_modes sym (fun k => w k * z k ^ 2)]
  ring

theorem real_modeMass (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) :
    modeMass S (realCoeff z) = ∑ k ∈ S, Frequency.R k 0 * z k ^ 2 := by
  exact realCoeff_mass sym z (fun k => Frequency.R k 0) (by simp [Frequency.R])

end PlasmaLean.Circular.Construction.Flow.Persist
