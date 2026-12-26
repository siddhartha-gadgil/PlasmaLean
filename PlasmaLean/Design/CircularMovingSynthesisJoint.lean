/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSynthesisSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Joint regularity in the sequence and angular variables -/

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




private def singleOperator (s : ℕ) (k : FaceMode) : ScalarModes →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => realCoeff (amplitude s x) k
      map_add' := by intros; simp
      map_smul' := by intros; simp } (2 / R k 0 ^ s)
    (fun x => by rw [div_mul_eq_mul_div]; exact coeff_bound s x k)

private theorem single_bound (s : ℕ) (k : FaceMode) : ‖singleOperator s k‖ ≤ 2 / R k 0 ^ s := by
  have p := one_le k 0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [div_mul_eq_mul_div]
  exact coeff_bound s x k

private def waveOperator (s : ℕ) (k : FaceMode) : ℂ →L[ℝ] (ScalarModes →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z => z • singleOperator s k
      map_add' := fun x y => by ext u; simp [add_mul]
      map_smul' := fun c z => by ext u; simp [mul_assoc] }
    (2 / R k 0 ^ s) (fun z => by
      change ‖z • singleOperator s k‖ ≤ _
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (single_bound s k) (norm_nonneg _))

private theorem wave_bound (s : ℕ) (k : FaceMode) : ‖waveOperator s k‖ ≤ 2 / R k 0 ^ s := by
  have p := one_le k 0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖z • singleOperator s k‖ ≤ _
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (single_bound s k) (norm_nonneg _)

/-- The evaluated Fourier series is jointly differentiable in the height and label. -/
theorem synthesis_joint {s m : ℕ} (hs : m + 4 ≤ s) :
    ContDiff ℝ m (fun p : ScalarModes × Plane => synthesis s p.1 p.2) := by
  let W := fun k => waveOperator s k ∘ faceWave k
  have b (n : ℕ) (k : FaceMode) (q : Plane) (hn : (n : WithTop ℕ∞) ≤ m) :
      ‖iteratedFDeriv ℝ n (W k) q‖ ≤ 2 * (1 / R k 0 ^ 4) := by
    have h : n ≤ m := by exact_mod_cast hn
    have p := one_le k 0
    apply ((waveOperator s k).norm_iteratedFDeriv_comp_left
      (faceWave_smooth k).contDiffAt hn).trans
    apply (mul_le_mul (wave_bound s k) (faceWave_bound k n q) (norm_nonneg _) (by positivity)).trans
    rw [← div_eq_mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by omega)) (by positivity)
  have c : ContDiff ℝ m (fun q => ∑' k, W k q) :=
    contDiff_tsum (v := fun _ k => 2 * (1 / R k 0 ^ 4))
      (fun k => (waveOperator s k).contDiff.comp (faceWave_smooth k))
      (fun _ _ => tail_summable.mul_left 2) (fun n k q hn => b n k q (by exact_mod_cast (show n ≤ m by exact_mod_cast hn)))
  have h := Complex.reCLM.contDiff.comp ((c.comp contDiff_snd).clm_apply
    (contDiff_fst (E := ScalarModes)))
  convert h using 1
  funext p
  have su : Summable (fun k => W k p.2) := by
    apply (tail_summable.mul_left 2).of_norm_bounded
    intro k
    simpa using b 0 k p.2 (by simp)
  have e := (ContinuousLinearMap.apply ℝ ℂ p.1).map_tsum su
  change (∑' k, harmonicTerm s p.1 k p.2).re =
    ((ContinuousLinearMap.apply ℝ ℂ p.1) (∑' k, W k p.2)).re
  rw [e]
  congr 1
  apply tsum_congr
  intro k
  exact mul_comm (realCoeff (amplitude s p.1) k) (faceWave k p.2)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
