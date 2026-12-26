/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLift
public import PlasmaLean.Design.CircularMovingSynthesisJoint

/-! # Joint smoothness of radially damped Fourier displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff


private def radial (k : FaceMode) : BoxPoint →L[ℝ] ℝ :=
  R k 0 • ContinuousLinearMap.fst ℝ ℝ Plane

private def angular : BoxPoint →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane

private def dampedWave (b : ℝ → ℝ) (k : FaceMode) (p : BoxPoint) :=
  b (radial k p) • faceWave k (angular p)

private theorem dampedWave_smooth {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (k : FaceMode) :
    ContDiff ℝ ∞ (dampedWave b k) :=
  (cb.comp (radial k).contDiff).smul ((faceWave_smooth k).comp angular.contDiff)

private theorem dampedWave_bound {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n k p,
      ‖iteratedFDeriv ℝ n (dampedWave b k) p‖ ≤ C n * R k 0 ^ n := by
  choose A hA using fun i : ℕ => (kb.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (cb.continuous_iteratedFDeriv (by simp))
  have pa (i) : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  refine ⟨fun n => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i,
    fun n => Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pa i),?_⟩
  intro n k p
  have r := zero_lt_one.trans_le (one_le k 0)
  have ar : ‖radial k‖ ≤ R k 0 := by
    rw [radial,norm_smul,Real.norm_of_nonneg r.le]
    exact mul_le_of_le_one_right r.le (ContinuousLinearMap.norm_fst_le _ _ _)
  have fb (i) : ‖iteratedFDeriv ℝ i (b ∘ radial k) p‖ ≤ A i * R k 0 ^ i := by
    rw [(radial k).iteratedFDeriv_comp_right cb p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul (hA i _) (pow_le_pow_left₀ (norm_nonneg _) ar i)
      (by positivity) (pa i)
  have gb (i) : ‖iteratedFDeriv ℝ i (faceWave k ∘ angular) p‖ ≤ R k 0 ^ i := by
    rw [angular.iteratedFDeriv_comp_right (faceWave_smooth k (n := ∞)) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le _ _ _))).trans (faceWave_bound k i _)
  refine (norm_iteratedFDeriv_smul_le (cb.comp (radial k).contDiff)
    ((faceWave_smooth k).comp angular.contDiff) p (n := n) (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (fb i) (by positivity)) (gb (n-i))
    (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (pa i) (by positivity)))).trans
  rw [mul_assoc,mul_assoc (A i),← pow_add,Nat.add_sub_of_le le,mul_assoc]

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


/-- The smoothed collar depends jointly on the sequence, radius and angles.
Four spare powers give normal convergence of all required derivative series. -/
theorem damped_joint {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
    {s m : ℕ} (hs : m + 4 ≤ s) :
    ContDiff ℝ m (fun p : ScalarModes × BoxPoint => damped s b p.1 p.2.1 p.2.2) := by
  obtain ⟨C,pc,bd⟩ := dampedWave_bound cb kb
  let W := fun k => waveOperator s k ∘ dampedWave b k
  have estimate (n : ℕ) (k : FaceMode) (q : BoxPoint) (hn : (n : WithTop ℕ∞) ≤ m) :
      ‖iteratedFDeriv ℝ n (W k) q‖ ≤ (2*C n) * (1 / R k 0 ^ 4) := by
    have h : n ≤ m := by exact_mod_cast hn
    have p := one_le k 0
    apply ((waveOperator s k).norm_iteratedFDeriv_comp_left
      ((dampedWave_smooth cb k).of_le (by simp)).contDiffAt hn).trans
    apply (mul_le_mul (wave_bound s k) (bd n k q) (norm_nonneg _) (by positivity)).trans
    rw [← div_eq_mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      ← mul_assoc 2 (C n),mul_assoc (2 * C n),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p (by omega))
      (mul_nonneg (by positivity) (pc n))
  have c : ContDiff ℝ m (fun q => ∑' k, W k q) :=
    contDiff_tsum (v := fun n k => 2 * C n * (1 / R k 0 ^ 4))
      (fun k => (waveOperator s k).contDiff.comp ((dampedWave_smooth cb k).of_le (by simp)))
      (fun n _ => tail_summable.mul_left (2*C n)) (fun n k q hn =>
        estimate n k q (by exact_mod_cast (show n ≤ m by exact_mod_cast hn)))
  have h := (c.comp contDiff_snd).clm_apply (contDiff_fst (E := ScalarModes))
  convert h using 1
  funext p
  have su : Summable (fun k => W k p.2) := by
    apply (tail_summable.mul_left (2*C 0)).of_norm_bounded
    intro k
    simpa using estimate 0 k p.2 (by simp)
  have e := (ContinuousLinearMap.apply ℝ ℂ p.1).map_tsum su
  change damped s b p.1 p.2.1 p.2.2 =
    (ContinuousLinearMap.apply ℝ ℂ p.1) (∑' k, W k p.2)
  rw [e]
  apply tsum_congr
  intro k
  change (profile b (R k 0) p.2.1 : ℂ) * realCoeff (amplitude s p.1) k * faceWave k p.2.2 =
    (profile b (R k 0) p.2.1 • faceWave k p.2.2) * realCoeff (amplitude s p.1) k
  rw [Complex.real_smul]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
