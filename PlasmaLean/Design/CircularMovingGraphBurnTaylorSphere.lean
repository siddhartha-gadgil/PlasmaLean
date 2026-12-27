/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnTaylor

/-! # Gaussian correlation at small rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff


private def radialFactor (F : ℝ → ℝ) (j : ℕ) (r : Ioi (0:ℝ)) :=
  Real.exp (-1*r.val^2)/gasZ 1 * F r.val * r.val^j

private theorem split_sphere (F : ℝ → ℝ) (j : ℕ) (P : Space → ℝ)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, P (r • x) = r^j*P x) :
    (∫ x, F ‖x‖ * P x ∂standard) =
      (∫ x, P x.val ∂(volume : Measure Space).toSphere) *
      ∫ r, radialFactor F j r ∂Measure.volumeIoiPow (Module.finrank ℝ Space-1) := by
  rw [integral_standard,← integral_prod_mul (fun x : Metric.sphere (0:Space) 1 => P x.val)
    (radialFactor F j)]
  rw [← (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)]
  rw [← restrict_compl_singleton (μ:=volume) (0:Space),
    ← integral_subtype_comap (measurableSet_singleton _).compl (fun x => gasMax 1 x*(F ‖x‖*P x))]
  rw [restrict_compl_singleton]
  apply integral_congr_ae
  filter_upwards with x
  let e := homeomorphUnitSphereProd Space
  have eq : ((e x).2.val) • (e x).1.val = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  have hh := hom _ (e x).2.property (e x).1.val
  rw [eq] at hh
  change gasMax 1 x.val * (F ‖x.val‖ * P x.val) =
    P (e x).1.val * radialFactor F j (e x).2
  rw [hh]
  simp only [e,gasMax,radialFactor,homeomorphUnitSphereProd_apply_snd_coe]
  ring

theorem radial_diagonal {f : Space → ℝ} (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (j : ℕ) (zero : (∫ x, f x*‖x‖^j ∂standard) = 0)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) ℝ) :
    (∫ x, f x*A (fun _ => x) ∂standard) = 0 := by
  obtain ⟨F,e⟩ := rad
  simp_rw [e] at zero ⊢
  rw [split_sphere F j (fun x => ‖x‖^j)
    (fun r hr x => by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow])] at zero
  have n : (∫ x, ‖x.val‖^j ∂(volume : Measure Space).toSphere) ≠ 0 := by
    have b (x : Metric.sphere (0:Space) 1) : ‖x.val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using x.property
    simp only [b,one_pow,integral_const,smul_eq_mul,mul_one,Measure.toSphere_real_apply_univ]
    have dim : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [dim]
    exact mul_ne_zero (by norm_num) (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne' (measure_ball_lt_top ..).ne).ne'
  rw [split_sphere F j (fun x => A (fun _ => x)) (fun r _ x => by
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp), (mul_eq_zero.mp zero).resolve_left n,mul_zero]


variable {f : Space → ℝ}

theorem odd_diagonal (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (j : ℕ) (odd : Odd j)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) ℝ) :
    (∫ x, f x*A (fun _ => x) ∂standard) = 0 := by
  obtain ⟨F,e⟩ := rad
  have b (x : Space) : A (fun _ => -x) = -A (fun _ => x) := by
    simpa [odd.neg_one_pow] using A.map_smul_univ (fun _ => (-1:ℝ)) (fun _ => x)
  rw [integral_standard]
  have h := integral_neg_eq_self (fun x => gasMax 1 x * (f x * A (fun _ => x))) volume
  simp only [gasMax,e,norm_neg,b,mul_neg,integral_neg] at h
  simp only [gasMax,e]
  linarith only [h]

theorem radial_zero_two (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (mean : ∫ x, f x ∂standard = 0) : DiagonalZero f 2 := by
  intro j hj
  interval_cases j
  · exact radial_diagonal rad 0 (by simpa using mean)
  · exact odd_diagonal rad 1 odd_one

theorem radial_zero_four (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (mean : ∫ x, f x ∂standard = 0)
    (cov : ∫ x, f x*(‖x‖^2-3/2) ∂standard = 0) : DiagonalZero f 4 := by
  have i : Integrable f standard := by
    rw [← integrable_norm_iff mf.aestronglyMeasurable]
    simpa using standard_weighted mf sf 0
  have j : Integrable (fun x => f x*‖x‖^2) standard := by
    rw [← integrable_norm_iff (by fun_prop)]
    simpa only [norm_mul,Real.norm_of_nonneg (sq_nonneg _)] using standard_weighted mf sf 2
  simp_rw [mul_sub] at cov
  rw [integral_sub j (i.mul_const _),integral_mul_const,mean,zero_mul,sub_zero] at cov
  intro n hn
  interval_cases n
  · exact radial_zero_two rad mean 0 (by norm_num)
  · exact radial_zero_two rad mean 1 (by norm_num)
  · exact radial_diagonal rad 2 cov
  · exact odd_diagonal rad 3 ⟨1,rfl⟩

theorem correlation_order_four (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (c : ContDiff ℝ 4 f) (sf : Integrable (fun x => f x ^ 2) standard)
    {C : ℝ} (bd : ∀ x, ‖iteratedFDeriv ℝ 4 f x‖ ≤ C)
    (mean : ∫ x, f x ∂standard = 0)
    (cov : ∫ x, f x*(‖x‖^2-3/2) ∂standard = 0) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, |correlation f t| ≤ M*t^4 :=
  correlation_taylor 3 c sf bd (radial_zero_four rad c.continuous.measurable sf mean cov)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
