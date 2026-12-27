/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLift

/-! # Angular finite differences of the damped collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


/-- Finite differences under angular translation of a collar function. -/
def angularDifference (F : ℝ → Plane → ℂ) (d : Plane) (h : ℝ) (n : ℕ) (t : ℝ) (q : Plane) :=
  Δ_[h] ^[n] (fun z => F t (q + z • d)) 0

private theorem translate_faceWave (k : FaceMode) (q d : Plane) (t : ℝ) :
    faceWave k (q+t • d) = faceWave k q *
      Complex.exp ((angularRate k d * t : ℝ) * Complex.I) := by
  simp only [faceWave,Newton.wave,phaseK_apply,embedPoint,← Complex.exp_add,angularRate,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_intCast]
  congr 1
  ring

/-- The Fourier symbol of an angular difference of step h. -/
def differenceFactor (d : Plane) (h : ℝ) (k : FaceMode) :=
  Complex.exp ((angularRate k d * h : ℝ) * Complex.I) - 1

theorem differenceFactor_sq (d : Plane) (h : ℝ) (k : FaceMode) :
    ‖differenceFactor d h k‖^2 = 2 - 2*cos (angularRate k d*h) := by
  simp only [differenceFactor,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linear_combination sin_sq_add_cos_sq (angularRate k d*h)

theorem angularDifference_collar (S : Finset FaceMode) (a : FaceMode → ℂ)
    (b : ℝ → ℝ) (d : Plane) (h : ℝ) (n : ℕ) :
    angularDifference (collar S a b) d h n =
      collar S (fun k => a k * differenceFactor d h k ^ n) b := by
  have e (r : ℝ) (q : Plane) (z : ℝ) :
      Δ_[h] ^[n] (fun t => collar S a b r (q+t • d)) z =
        collar S (fun k => a k * differenceFactor d h k ^ n) b r (q+z • d) := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',fwdDiff,ih,ih,add_smul,← add_assoc]
      unfold collar facePoly
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only
      rw [translate_faceWave k (q+z • d) d h,pow_succ]
      unfold differenceFactor
      ring
  funext r q
  simpa only [angularDifference,zero_smul,add_zero] using e r q 0

/-- The complete angular-difference energy estimate at arbitrary order. -/
theorem damped_difference_bound {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
    (a : FaceMode → ℂ) (d : Plane) (h : ℝ) (n : ℕ)
    (ha : Summable (fun k => R k 0 * ‖a k‖^2 * (2-2*cos (angularRate k d*h))^n)) :
    Integrable (cylinderFirst (angularDifference (dampedSeries b a) d h n)) ∧
      (∫ t, cylinderFirst (angularDifference (dampedSeries b a) d h n) t) ≤
        profileEnergy b 1 * ∑' k, R k 0 * ‖a k‖^2 * (2-2*cos (angularRate k d*h))^n := by
  let c := fun k => a k * differenceFactor d h k ^ n
  have hc (k) : R k 0 * ‖c k‖^2 = R k 0 * ‖a k‖^2 * (2-2*cos (angularRate k d*h))^n := by
    unfold c
    rw [norm_mul,mul_pow,norm_pow,← pow_mul,mul_comm n, pow_mul,differenceFactor_sq,mul_assoc]
  simp_rw [← hc]
  apply collar_limit_bound cb kb (a := c) (by simpa only [hc] using ha)
  intro t ht
  filter_upwards [damped_truncated kb a ht] with m hm
  rw [show collar (square m) c b = _ from (angularDifference_collar (square m) a b d h n).symm]
  filter_upwards [hm] with r hr
  funext q
  simp only [angularDifference,hr]

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
