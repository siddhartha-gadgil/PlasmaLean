/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAtom

/-! # Real traces and angular translations of individual Fourier modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff

open Frequency CoilControl PhaseData

namespace Frequency

/-- Real signed coordinates synthesize cosine minus sine, including at zero. -/
theorem realPoly_signed {S : Finset FaceMode} (sym : ∀ k ∈ S, -k ∈ S)
    (z : FaceMode → ℝ) (q : Plane) :
    realPoly S z q = ∑ k ∈ S, z k * ((faceWave k q).re - (faceWave k q).im) := by
  let F := fun k => z k * ((faceWave k q).re - (faceWave k q).im)
  have eq (k : FaceMode) : (realCoeff z k * faceWave k q).re = (F k + F (-k))/2 := by
    simp [F,realCoeff_apply,Complex.mul_re,faceWave_neg]
    ring
  rw [realPoly_apply,facePoly,Complex.re_sum]
  simp_rw [eq]
  rw [← Finset.sum_div,Finset.sum_add_distrib,sum_neg_modes sym F]
  change _ = ∑ k ∈ S, F k
  ring

private theorem single_trace (s : ℕ) (b c : Bool) (k : FaceMode) (q : Plane) :
    synthesis s (if c then (atom s b k).2 else (atom s b k).1) q =
      if c = b then (faceWave k q).re - (faceWave k q).im else 0 := by
  obtain ⟨n,hn⟩ := mem_square k
  let j : TwoFaces (square n) := (b,⟨k,hn⟩)
  have hj : pairBuild s n (Pi.single j 1) = atom s b k := pairBuild_single s n j
  rw [← hj]
  have e : (if c then (pairBuild s n (Pi.single j 1)).2 else
      (pairBuild s n (Pi.single j 1)).1) = component c (build s (square n) (Pi.single j 1)) := by
    cases c <;> rfl
  rw [e]
  change height s c (build s (square n) (Pi.single j 1)) q = _
  rw [height_build s (square_symm n),realPoly_signed (square_symm n),Finset.sum_eq_single_of_mem k hn]
  · simp [onFace,hn,j,Pi.single_apply]
  · intro l hl ne
    simp [onFace,hl,j,ne]

theorem atom_fst (s : ℕ) (b : Bool) (k : FaceMode) (q : Plane) :
    synthesis s (atom s b k).1 q =
      if b then 0 else (faceWave k q).re - (faceWave k q).im := by
  cases b <;> exact single_trace s _ false k q

theorem atom_snd (s : ℕ) (b : Bool) (k : FaceMode) (q : Plane) :
    synthesis s (atom s b k).2 q =
      if b then (faceWave k q).re - (faceWave k q).im else 0 := by
  cases b <;> exact single_trace s _ true k q

def angularRate (k : FaceMode) (e : Plane) : ℝ := k.1 * e.1 + k.2 * e.2

theorem signed_translate (k : FaceMode) (q e : Plane) (t : ℝ) :
    (faceWave k (q+t • e)).re - (faceWave k (q+t • e)).im =
      cos (angularRate k e * t) * ((faceWave k q).re - (faceWave k q).im) -
      sin (angularRate k e * t) * ((faceWave (-k) q).re - (faceWave (-k) q).im) := by
  have h : faceWave k (q+t • e) = faceWave k q *
      Complex.exp ((angularRate k e * t : ℝ) * Complex.I) := by
    simp only [faceWave,Newton.wave,phaseK_apply,embedPoint,← Complex.exp_add,angularRate,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 1
    ring
  rw [h,faceWave_neg]
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
  ring

theorem atom_fst_translate (s : ℕ) (b : Bool) (k : FaceMode) (q e : Plane) (t : ℝ) :
    synthesis s (atom s b k).1 (q+t • e) =
      cos (angularRate k e * t) * synthesis s (atom s b k).1 q -
      sin (angularRate k e * t) * synthesis s (atom s b (-k)).1 q := by
  cases b <;> simp only [atom_fst,Bool.false_eq_true,ite_false,ite_true,mul_zero,sub_zero]
  exact signed_translate k q e t

theorem atom_snd_translate (s : ℕ) (b : Bool) (k : FaceMode) (q e : Plane) (t : ℝ) :
    synthesis s (atom s b k).2 (q+t • e) =
      cos (angularRate k e * t) * synthesis s (atom s b k).2 q -
      sin (angularRate k e * t) * synthesis s (atom s b (-k)).2 q := by
  cases b <;> simp only [atom_snd,Bool.false_eq_true,ite_false,ite_true,mul_zero,sub_zero]
  exact signed_translate k q e t

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
