/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealModes

/-! # The dual real Fourier load and its exact weighted square sum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

def loadCoeff (y : Label) (k : FaceMode) :=
  faceMean (fun q => (y q : ℂ) * conj (faceWave k q))

def realLoad (y : Label) (k : FaceMode) :=
  (2*π)^2 * ((loadCoeff y k).re + (loadCoeff y k).im)

theorem facePoly_load (S : Finset FaceMode) (a : FaceMode → ℂ) {y : Label}
    (cy : Continuous y) :
    SmoothBoundary.cell (fun q => (facePoly S a q).re * y q) =
      (2*π)^2 * ∑ k ∈ S, (a k * conj (loadCoeff y k)).re := by
  let F := fun (k : FaceMode) (q : Plane) => a k * conj ((y q:ℂ) * conj (faceWave k q))
  have c (k) : Continuous (F k) := by
    have cw : Continuous (faceWave k) := (faceWave_diff k).continuous
    exact continuous_const.mul ((Complex.continuous_ofReal.comp cy).mul cw.star).star
  have e (q) : facePoly S a q * (y q : ℂ) = ∑ k ∈ S, F k q := by
    simp only [facePoly,Finset.sum_mul,F,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have b := cell_faceMean (F := fun q => facePoly S a q * (y q:ℂ))
    ((facePoly_cont S a).mul (Complex.continuous_ofReal.comp cy))
  have m : faceMean (fun q => facePoly S a q * (y q:ℂ)) =
      ∑ k ∈ S, a k * conj (loadCoeff y k) := by
    simp_rw [e]
    rw [faceMean_sum S F c]
    simp only [F,faceMean_mul,faceMean_conj,loadCoeff]
  rw [m,Complex.re_sum] at b
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using b

theorem loadCoeff_neg (y : Label) (k : FaceMode) :
    loadCoeff y (-k) = conj (loadCoeff y k) := by
  unfold loadCoeff
  rw [← faceMean_conj]
  simp only [faceWave_neg,map_mul,Complex.conj_ofReal]

theorem realCoeff_load (y : Label) (k : FaceMode) :
    realCoeff (realLoad y) k = (((2*π)^2 : ℝ) : ℂ) * loadCoeff y k := by
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    simp [realCoeff_apply,realLoad,loadCoeff_neg]
    ring
  · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    simp [realCoeff_apply,realLoad,loadCoeff_neg]
    ring

variable {S : Finset FaceMode}

theorem realLoad_cell (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ)
    {y : Label} (cy : Continuous y) :
    SmoothBoundary.cell (fun q => realPoly S z q * y q) = ∑ k ∈ S, z k * realLoad y k := by
  simp_rw [realPoly_apply]
  rw [facePoly_load S (realCoeff z) cy,Finset.mul_sum]
  have e (k : FaceMode) : (2*π)^2 * (realCoeff z k * conj (loadCoeff y k)).re =
      (z k * realLoad y k + z (-k) * realLoad y (-k)) / 2 := by
    simp [realCoeff_apply,realLoad,loadCoeff_neg]
    ring
  simp_rw [e]
  rw [← Finset.sum_div,Finset.sum_add_distrib,sum_neg_modes sym (fun k => z k * realLoad y k)]
  ring

theorem realLoad_mass (sym : ∀ k ∈ S, -k ∈ S) (y : Label) (w : FaceMode → ℝ)
    (even : ∀ k, w (-k) = w k) :
    (∑ k ∈ S, w k * realLoad y k ^ 2) = (2*π)^4 * ∑ k ∈ S, w k * ‖loadCoeff y k‖^2 := by
  rw [← realCoeff_mass sym (realLoad y) w even,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [realCoeff_load,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist
