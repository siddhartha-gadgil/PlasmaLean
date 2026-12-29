/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Square

/-! # Finite Fourier tests of rough heights in the reference labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f g : Label}
variable (S : Finset FaceMode) (a : FaceMode → ℂ)

theorem wave_int (h : Square f) (k : FaceMode) :
    Integrable (fun q => (f q:ℂ) * conj (faceWave k q)) cellMeasure :=
  h.ofReal.integrable_mul (mem (faceWave_diff k).continuous.star 2)

theorem coeff_integral (h : Square f) (k : FaceMode) :
    (∫ q, (f q:ℂ) * conj (faceWave k q) ∂cellMeasure) =
      ((2*(π:ℂ))^2) * loadCoeff f k := by
  unfold loadCoeff faceMean
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  rw [cellMeasure,integral_prod _ (wave_int h k)]
  have a : (2*(π:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ a,one_pow,one_mul]

theorem coeff_sub (h : Square f) (b : Square g) (k : FaceMode) :
    loadCoeff (f-g) k = loadCoeff f k - loadCoeff g k := by
  have a : (2*(π:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  apply mul_left_cancel₀ (pow_ne_zero 2 a)
  rw [mul_sub,← coeff_integral h k,← coeff_integral b k,← coeff_integral (h.sub b) k,
    ← integral_sub (wave_int h k) (wave_int b k)]
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]

theorem poly_pair (h : Square f) :
    (∫ q, (facePoly S a q).re * f q ∂cellMeasure) =
      (2*π)^2 * ∑ k ∈ S, (a k * conj (loadCoeff f k)).re := by
  rw [Finset.mul_sum]
  let u := fun (k : FaceMode) (q : Plane) => a k * ((f q:ℂ) * conj (faceWave (-k) q))
  have m (k) : Integrable (u k) cellMeasure :=
    (wave_int h (-k)).const_mul _
  have e (q) : (facePoly S a q).re * f q = ∑ k ∈ S, (u k q).re := by
    rw [← Complex.re_sum]
    have w : (∑ k ∈ S, u k q) = facePoly S a q * (f q:ℂ) := by
      simp only [facePoly,Finset.sum_mul,u,faceWave_neg,starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [w]
    simp
  simp_rw [e]
  rw [integral_finsetSum S (f := fun k q => (u k q).re) (fun k _ => (m k).re)]
  apply Finset.sum_congr rfl
  intro k _
  change (∫ q, Complex.reCLM (u k q) ∂cellMeasure) = _
  rw [ContinuousLinearMap.integral_comp_comm _ (m k)]
  simp only [u,integral_const_mul,coeff_integral h (-k),loadCoeff_neg,Complex.reCLM_apply]
  rw [mul_left_comm,show (2*(π:ℂ))^2 = ((↑((2*π)^2:ℝ)):ℂ) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
