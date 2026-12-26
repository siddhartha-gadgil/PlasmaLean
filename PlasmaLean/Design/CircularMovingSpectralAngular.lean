/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralTrace
public import PlasmaLean.Design.CircularMovingOrbitTraceStack

/-! # Bounded angular derivatives on normalized Fourier coordinates -/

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

private def waveProbe (k : FaceMode) : Label :=
  fun q => (facePoly {k} (fun _ => 1 + Complex.I) q).re

private theorem waveProbe_eq (k : FaceMode) (q : Plane) :
    waveProbe k q = (faceWave k q).re - (faceWave k q).im := by
  simp [waveProbe,facePoly,Complex.mul_re]

private theorem waveProbe_cont (k : FaceMode) : ContDiff ℝ 1 (waveProbe k) :=
  facePoly_real_smooth _ _

private theorem waveProbe_per (k : FaceMode) : Periodic (waveProbe k) :=
  facePoly_real_periodic _ _

private theorem waveProbe_along (k : FaceMode) (t : ℝ) (q : Plane) :
    along t (waveProbe k) q = -((k.1:ℝ)*t + (k.2:ℝ)) * waveProbe (-k) q := by
  rw [waveProbe_eq,faceWave_neg]
  unfold SmoothBoundary.along waveProbe
  rw [facePoly_real_fderiv,facePoly_fderiv]
  simp [facePoly,Complex.mul_re,Complex.mul_im]
  ring

variable {h : Label}

private theorem waveProbe_pair (c : Continuous h) (k : FaceMode) :
    SmoothBoundary.cell (waveProbe k * h) = realLoad h k := by
  have h' := facePoly_load {k} (fun _ => 1 + Complex.I) c
  change SmoothBoundary.cell (fun q => (facePoly {k} (fun _ => 1 + Complex.I) q).re * h q) = _
  simpa only [Finset.sum_singleton,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
    add_zero,zero_add,one_mul,sub_neg_eq_add,realLoad] using h'


theorem realLoad_along_one (c : ContDiff ℝ 1 h) (p : Periodic h) (k : FaceMode) (t : ℝ) :
    realLoad (along t h) k = ((k.1:ℝ)*t + (k.2:ℝ)) * realLoad h (-k) := by
  have ca : Continuous (along t h) :=
    (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← waveProbe_pair ca,← waveProbe_pair c.continuous,parts (waveProbe_cont k) (waveProbe_per k) c p]
  simp only [SmoothBoundary.cell,Pi.mul_apply,waveProbe_along,mul_assoc,
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,neg_mul,neg_neg]

def reverseModes : ScalarModes →ₗ[ℝ] ScalarModes where
  toFun x := ⟨fun k => x (-k),by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    exact (memℓp_gen_iff hp).mpr (((memℓp_gen_iff hp).mp (lp.memℓp x)).comp_injective neg_injective)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reverseBound (x : ScalarModes) : ‖reverseModes x‖ ≤ 1 * ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have a := ((Equiv.neg FaceMode).hasSum_iff.mpr (lp.hasSum_norm hp x)).unique
    (lp.hasSum_norm hp (reverseModes x))
  norm_num at a
  rw [one_mul]
  exact a.ge

theorem ratio_bound (t : ℝ) (k : FaceMode) :
    |((k.1:ℝ)*t+k.2)/R k 0| ≤ |t|+1 := by
  have pos := zero_lt_one.trans_le (one_le k 0)
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  nlinarith [abs_nonneg t,abs_nonneg (k.1:ℝ),abs_nonneg (k.2:ℝ),
    mul_nonneg (abs_nonneg t) (abs_nonneg (k.2:ℝ))]

def derivativeAlong (t : ℝ) : ScalarModes →L[ℝ] ScalarModes :=
  (lp.mapCLM 2 (fun k : FaceMode => (((k.1:ℝ)*t+k.2)/R k 0) • ContinuousLinearMap.id ℝ ℝ)
    (show 0 ≤ |t|+1 by positivity) (fun k => by
      rw [norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one]
      exact ratio_bound t k)).comp (reverseModes.mkContinuous 1 reverseBound)

variable {s : ℕ}

theorem derivativeAlong_apply (hs : 5 ≤ s) (t : ℝ) (x : ScalarModes) :
    synthesis s (derivativeAlong t x) = along t (synthesis (s+1) x) := by
  have c₂ : ContDiff ℝ 2 (synthesis (s+1) x) := synthesis_smooth (m := 2) (by omega) x
  have c : ContDiff ℝ 1 (synthesis (s+1) x) := c₂.of_le (by norm_num)
  have le : 4 ≤ s := by omega
  have p := synthesis_periodic (s := s+1) x
  refine realLoad_unique (synthesis_continuous le _) (synthesis_periodic _)
    ((c.continuous_fderiv one_ne_zero).clm_apply continuous_const) (p.along_per c₂ t) ?_
  funext k
  rw [realLoad_along_one c p,realLoad_synthesis le,realLoad_synthesis (s := s+1) (by omega)]
  change (2*π)^2 * (((k.1:ℝ)*t+k.2)/R k 0 * x (-k) / R k 0 ^ s) =
    _ * ((2*π)^2 * (x (-k) / R (-k) 0 ^ (s+1)))
  rw [show R (-k) 0 = R k 0 by simp [R],pow_succ]
  ring

def angularDerivative (e : Plane) : ScalarModes →L[ℝ] ScalarModes :=
  e.1 • derivativeAlong 1 + (e.2 - e.1) • derivativeAlong 0

theorem angularDerivative_apply (hs : 5 ≤ s) (e q : Plane) (x : ScalarModes) :
    evaluate (s := s) (by omega) q (angularDerivative e x) = fderiv ℝ (synthesis (s+1) x) q e := by
  simp only [angularDerivative,add_apply,smul_apply,map_add,map_smul,evaluate_apply,
    derivativeAlong_apply hs,SmoothBoundary.along]
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
