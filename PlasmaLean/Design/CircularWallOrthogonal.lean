/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallEnergy

/-! # Orthogonality of Fourier characters on an angular face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

def faceMean (F : Plane → ℂ) : ℂ :=
  ((2*(Real.pi:ℂ))⁻¹)^2 * ∫ x in (0:ℝ)..2*Real.pi, ∫ y in (0:ℝ)..2*Real.pi, F (x,y)

def faceWave (k : ℤ × ℤ) (z : Plane) := wave k (embedPoint z)

theorem faceWave_sub (k l : ℤ × ℤ) (z : Plane) :
    faceWave k z * conj (faceWave l z) = faceWave (k-l) z := by
  simp only [faceWave,wave,phaseK_apply,embedPoint,← Complex.exp_conj,← Complex.exp_add,
    map_mul,map_add,map_intCast,Complex.conj_ofReal,Complex.conj_I,Prod.fst_sub,
    Prod.snd_sub,Int.cast_sub]
  congr 1
  ring

theorem faceWave_mean (k : ℤ × ℤ) :
    faceMean (faceWave k) = if k = 0 then 1 else 0 := by
  let a : Mode → ℂ := fun j => if j = k.swap then 1 else 0
  have su : Summable a := summable_of_ne_finset_zero (s := {k.swap})
    (fun j hj => by simp [a,show j ≠ k.swap by simpa using hj])
  have eq (z : Angles) : series a z = wave k.swap z := by
    rw [series,tsum_eq_single k.swap]
    · simp [a]
    intro j hj
    simp [a,hj]
  have swap (x y : ℝ) : wave k.swap (y,x) = faceWave k (x,y) := by
    simp only [faceWave,wave,phaseK_apply,embedPoint,Prod.fst_swap,Prod.snd_swap]
    rw [add_comm]
  have m := series_mean su
  simp only [coeff2,CoilControl.Newton.row,coeff1,Prod.fst_zero,Prod.snd_zero,
    Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,eq,swap,
    intervalIntegral.integral_const_mul,← mul_assoc,← sq] at m
  rw [faceMean,m]
  simp [a,Prod.ext_iff,eq_comm,and_comm]

theorem face_orthogonal (k l : ℤ × ℤ) :
    faceMean (fun z => faceWave k z * conj (faceWave l z)) = if k=l then 1 else 0 := by
  simp only [faceWave_sub,faceWave_mean,sub_eq_zero]

end PlasmaLean.Circular.Construction.Flow.Persist
