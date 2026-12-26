/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralRecovery

/-! # Rapid decay of the real Fourier loads of smooth periodic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

open MeasureTheory

namespace Frequency

open scoped ContDiff

private def test (k : FaceMode) : Label :=
  fun q => (facePoly {k} (fun _ => 1 + Complex.I) q).re

private theorem test_eq (k : FaceMode) (q : Plane) :
    test k q = (faceWave k q).re - (faceWave k q).im := by
  simp [test,facePoly,Complex.mul_re]

private theorem test_cont (k : FaceMode) : ContDiff ℝ 1 (test k) :=
  facePoly_real_smooth _ _

private theorem test_per (k : FaceMode) : Periodic (test k) :=
  facePoly_real_periodic _ _

private theorem test_along (k : FaceMode) (t : ℝ) (q : Plane) :
    along t (test k) q = -((k.1:ℝ)*t + (k.2:ℝ)) * test (-k) q := by
  rw [test_eq,faceWave_neg]
  unfold SmoothBoundary.along test
  rw [facePoly_real_fderiv,facePoly_fderiv]
  simp [facePoly,Complex.mul_re,Complex.mul_im]
  ring

variable {h : Label}

private theorem test_pair (c : Continuous h) (k : FaceMode) :
    SmoothBoundary.cell (test k * h) = realLoad h k := by
  have h' := facePoly_load {k} (fun _ => 1 + Complex.I) c
  change SmoothBoundary.cell (fun q => (facePoly {k} (fun _ => 1 + Complex.I) q).re * h q) = _
  simpa only [Finset.sum_singleton,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
    add_zero,zero_add,one_mul,sub_neg_eq_add,realLoad] using h'

private theorem along_smooth (c : ContDiff ℝ ∞ h) (t : ℝ) : ContDiff ℝ ∞ (along t h) :=
  (c.fderiv_right (by simp)).clm_apply contDiff_const

/-- Integration by parts interchanges opposite real modes. -/
theorem realLoad_along (c : ContDiff ℝ ∞ h) (p : Periodic h) (k : FaceMode) (t : ℝ) :
    realLoad (along t h) k = ((k.1:ℝ)*t + (k.2:ℝ)) * realLoad h (-k) := by
  rw [← test_pair (along_smooth c t).continuous,← test_pair c.continuous,
    parts (test_cont k) (test_per k) (c.of_le (by simp)) p]
  simp only [SmoothBoundary.cell,Pi.mul_apply,test_along,mul_assoc,
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,neg_mul,neg_neg]

private theorem uniform_load (c : Continuous h) : ∃ C : ℝ, ∀ k, |realLoad h k| ≤ C := by
  refine ⟨∫ q, 2 * |h q| ∂cellMeasure,?_⟩
  intro k
  have ct := (test_cont k).continuous
  rw [← test_pair c,cell_eq (ct.mul c),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (cell_integrable (ct.mul c)).norm
    (cell_integrable (continuous_const.mul c.abs))
  intro q
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,test_eq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have a := Complex.abs_re_le_norm (faceWave k q)
  have b := Complex.abs_im_le_norm (faceWave k q)
  rw [faceWave_norm] at a b
  exact (abs_sub _ _).trans (by linarith)

/-- The directions (0,1) and (1,1) control both frequency coordinates. -/
theorem realLoad_decay (n : ℕ) (c : ContDiff ℝ ∞ h) (p : Periodic h) :
    ∃ C : ℝ, ∀ k, R k 0 ^ n * |realLoad h k| ≤ C := by
  induction n generalizing h with
  | zero => simpa using uniform_load c.continuous
  | succ n ih =>
    obtain ⟨B,hb⟩ := ih c p
    obtain ⟨X,hx⟩ := ih (along_smooth c 1) (p.along_per (c.of_le (by simp)) 1)
    obtain ⟨Y,hy⟩ := ih (along_smooth c 0) (p.along_per (c.of_le (by simp)) 0)
    refine ⟨B + X + 2*Y,?_⟩
    intro k
    have u := hx (-k)
    have v := hy (-k)
    have rn : R (-k) 0 = R k 0 := by simp [R]
    rw [realLoad_along c p,rn,neg_neg,abs_mul] at u v
    simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,mul_one,mul_zero,zero_add,
      ← neg_add,abs_neg] at u v
    have bound : R k 0 ≤ 1 + |(k.1:ℝ)+k.2| + 2*|(k.2:ℝ)| := by
      simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
      have a := abs_sub ((k.1:ℝ)+k.2) (k.2:ℝ)
      rw [add_sub_cancel_right] at a
      linarith
    have pos := zero_lt_one.trans_le (one_le k 0)
    rw [pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bound (pow_nonneg pos.le n)) (abs_nonneg _))
    linarith only [hb k,u,v]

/-- Smooth periodic real loads belong to every integer Sobolev scale. -/
theorem realLoad_summable (s : ℕ) (c : ContDiff ℝ ∞ h) (p : Periodic h) :
    Summable (fun k : FaceMode => (R k 0 ^ s * realLoad h k)^2) := by
  obtain ⟨C,bd⟩ := realLoad_decay (s+2) c p
  apply (tail_summable.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro k
  have pos := zero_lt_one.trans_le (one_le k 0)
  have b := pow_le_pow_left₀ (by positivity) (bd k) 2
  rw [pow_add,mul_pow,sq_abs] at b
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) b

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
