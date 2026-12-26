/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialDifference
public import PlasmaLean.Design.CircularMovingFlatCollar

/-! # Infinite damped collars and their exact half-derivative cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


/-- Two-sided extension by frequencies, using a single rescaled bump. -/
def dampedSeries (b : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) (q : Plane) : ℂ :=
  ∑' k, (profile b (R k 0) t : ℂ) * a k * faceWave k q

/-- The extension of a real spectral displacement. -/
def damped (s : ℕ) (b : ℝ → ℝ) (x : ScalarModes) :=
  dampedSeries b (realCoeff (amplitude s x))

theorem damped_zero (s : ℕ) {b : ℝ → ℝ} (hb : b 0 = 1) (x : ScalarModes) (q : Plane) :
    damped s b x 0 q = (synthesis s x q : ℂ) := by
  simp [damped,dampedSeries,profile,hb,synthesis_complex,harmonicTerm]

variable {b : ℝ → ℝ} {a : FaceMode → ℂ}

private theorem profile_truncated (kb : HasCompactSupport b) {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r in 𝓝 t, ∀ k ∉ square n, profile b (R k 0) r = 0 := by
  obtain ⟨ρ,hρ⟩ := kb.isBounded.subset_ball (0:ℝ)
  have pt := half_pos (abs_pos.mpr ht)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ρ/(|t|/2)))]
    with n hn
  filter_upwards [(continuous_abs.continuousAt (x := t)).eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr ht)))] with r hr
  intro k hk
  by_contra ne
  have h := hρ (subset_tsupport b (show R k 0 * r ∈ Function.support b from ne))
  rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (zero_lt_one.trans_le (one_le k 0))] at h
  have small : R k 0 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ pt
    exact (mul_le_mul_of_nonneg_left hr.le (zero_le_one.trans (one_le k 0))).trans
      (h.le.trans ((div_le_iff₀ pt).mp hn))
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at small
  have u : |(k.1:ℝ)| ≤ n := by linarith [abs_nonneg (k.2:ℝ)]
  have v : |(k.2:ℝ)| ≤ n := by linarith [abs_nonneg (k.1:ℝ)]
  apply hk
  rw [square,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro (abs_le.mp u) (abs_le.mp v)

/-- Outside the central slice, a whole neighbourhood has finite Fourier support. -/
theorem damped_truncated (kb : HasCompactSupport b) (a : FaceMode → ℂ) {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, dampedSeries b a =ᶠ[𝓝 t] collar (square n) a b := by
  filter_upwards [profile_truncated kb ht] with n hn
  filter_upwards [hn] with r hr
  funext q
  exact tsum_eq_sum (fun k hk => by rw [hr k hk]; simp)

theorem collar_limit_bound {F : ℝ → Plane → ℂ} (cb : ContDiff ℝ ∞ b)
    (kb : HasCompactSupport b) (ha : Summable (fun k => R k 0 * ‖a k‖^2))
    (hf : ∀ t : ℝ, t ≠ 0 → ∀ᶠ n : ℕ in atTop, F =ᶠ[𝓝 t] collar (square n) a b) :
    Integrable (cylinderFirst F) ∧
    (∫ t, cylinderFirst F t) ≤ profileEnergy b 1 * ∑' k, R k 0 * ‖a k‖^2 := by
  let G := fun n => cylinderFirst (collar (square n) a b)
  have lim : ∀ᵐ t, Tendsto (fun n => G n t) atTop (𝓝 (cylinderFirst F t)) := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff,measure_singleton]] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [hf t ht] with n hn
    have d (q : Plane) : deriv (fun r => F r q) t =
        deriv (fun r => collar (square n) a b r q) t :=
      (hn.fun_comp (fun h => h q)).deriv_eq
    simp only [G,cylinderFirst,d,hn.self_of_nhds]
  have ig (n) : Integrable (G n) := (collar_bound (square n) a cb kb).1
  have p : 0 ≤ profileEnergy b 1 := integral_nonneg fun _ => by dsimp; positivity
  have pk (k : FaceMode) : 0 ≤ R k 0 * ‖a k‖^2 :=
    mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
  have bd : liminf (fun n => ∫⁻ t, ‖G n t‖ₑ) atTop ≤
      ENNReal.ofReal (profileEnergy b 1 * ∑' k, R k 0 * ‖a k‖^2) := by
    refine (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards with n
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (ig n)]
    have en (t) : ‖G n t‖ = G n t := Real.norm_of_nonneg
      (collar_nonneg _ _ (cb.differentiable (by simp)) t)
    simp_rw [en]
    exact ENNReal.ofReal_le_ofReal ((collar_bound (square n) a cb kb).2.trans
      (mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ (fun k _ => pk k)) p))
  have ii := integrable_of_tendsto lim (fun n => (ig n).aestronglyMeasurable)
    (bd.trans_lt ENNReal.ofReal_lt_top).ne
  have lb := (lintegral_eNorm_le_liminf_of_tendsto lim
    (fun n => (ig n).aestronglyMeasurable.aemeasurable.eNorm)).trans bd
  rw [← ofReal_integral_norm_eq_lintegral_eNorm ii,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg p (tsum_nonneg pk))] at lb
  exact ⟨ii,(integral_mono ii ii.norm (fun t => Real.le_norm_self _)).trans lb⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
