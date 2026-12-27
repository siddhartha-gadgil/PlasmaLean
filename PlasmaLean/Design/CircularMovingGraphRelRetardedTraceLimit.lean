/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceAbsolute

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem Test.mod_moment (w : Test φ) (s : ℝ) (y : Total) :
    Tendsto (fun n => moment φ s ((modE n).lift y)) atTop (𝓝 (moment φ s (absolute y))) := by
  have a := ((probe (w.obs s)).continuous.tendsto _).comp (modE_tendsto y)
  simpa only [Function.comp_def,w.probe_eq,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp a

theorem Test.mod_integral (w : Test φ) {y : ℝ → Total} (cy : Continuous y) (p : 0 ≤ T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..T, moment φ s ((modE n).lift (y s))) atTop
      (𝓝 (∫ s in (0:ℝ)..T, moment φ s (absolute (y s)))) := by
  obtain ⟨C,b⟩ := w.bound
  simp_rw [intervalIntegral.integral_of_le p]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (w.continuous_moment
      (((modE n).lip.continuous_compLp (modE n).zero).comp cy)).aestronglyMeasurable)
    ?_ (((cy.norm.mul (continuous_const (y:=|C|))).intervalIntegrable (μ:=volume) 0 T).1) (ae_of_all _ fun s => w.mod_moment s (y s))
  filter_upwards with n
  filter_upwards with s
  simp only [Pi.mul_apply]
  have j := (modE n).lip.norm_compLp_le (modE n).zero (y s)
  rw [show ((modE n).C:ℝ) = 1 by rfl,one_mul] at j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right j (abs_nonneg C))
  rw [L1.norm_eq_integral_norm,← integral_mul_const]
  unfold moment
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.mul_const _)
  filter_upwards with z
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Complex.norm_real] using (b s z).trans (le_abs_self C)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
