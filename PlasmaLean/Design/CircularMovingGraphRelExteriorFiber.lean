/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorResidual

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Profile}

/-- A compact radial comparator has a single integrable majorant for its electric transport. -/
theorem electric_cost (q : Fin 6 → ℝ) (cy : ∀ i, ContDiff ℝ 1 (Y i))
    (sy : ∀ i, HasCompactSupport (Y i)) :
    ∃ b : Species.Momentum → ℝ, Integrable b Species.μ ∧ (∀ y, 0 ≤ b y) ∧
      ∀ t E y, |electric Y q t E y| ≤ b y * ‖E‖ := by
  choose C c using fun i => ((sy i).fderiv ℝ).exists_bound_of_continuous
    ((cy i).continuous_fderiv (by simp))
  let K := ⋃ i, (fun z : ℝ × Space => (i,z.2)) '' tsupport (fderiv ℝ (Y i))
  have k : IsCompact K := isCompact_iUnion fun i =>
    ((sy i).fderiv ℝ).isCompact.image (continuous_const.prodMk continuous_snd)
  let b := K.indicator (fun _ => ‖C‖ * ‖q‖)
  refine ⟨b,(integrableOn_const k.measure_lt_top.ne).integrable_indicator k.measurableSet,
    fun y => indicator_nonneg (fun _ _ => by positivity) y,?_⟩
  intro t E y
  by_cases hy : y ∈ K
  · simp only [b,indicator_of_mem hy]
    unfold electric
    rw [← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg
      ((c _ _).trans ((le_abs_self _).trans (norm_le_pi_norm C y.1)))
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm q y.1) (norm_nonneg _))
      (by positivity) (by positivity)
  · have z : fderiv ℝ (Y y.1) (t,y.2) = 0 := by
      by_contra h
      exact hy (mem_iUnion.mpr ⟨y.1,(t,y.2),subset_tsupport _ h,rfl⟩)
    simp [electric,z,b,hy]

theorem fiber_cost (a : Source q T ρ M N P G)
    {b : Species.Momentum → ℝ} (ib : Integrable b Species.μ)
    (eb : ∀ t E y, |electric Y q t E y| ≤ b y * ‖E‖)
    {t : ℝ} {U V : Cell}
    (ode : ∀ᵐ y ∂Species.μ, dt Y t y = G t V y - ρ * V y)
    {E : Space} {w : Species.Momentum → ℝ} (iw : Integrable w Species.μ)
    (eq : ∀ᵐ y ∂Species.μ, w y = G t U y - ρ * U y - (dt Y t y + electric Y q t E y)) :
    (∫ y, |w y| ∂Species.μ) ≤ ((a.K:ℝ) + ρ) * ‖U - V‖ + (∫ y, b y ∂Species.μ) * ‖E‖ := by
  let J := G t U - G t V - ρ • (U-V)
  have e : ‖J‖ ≤ ((a.K:ℝ) + ρ) * ‖U - V‖ := by
    rw [add_mul]
    apply (norm_sub_le _ _).trans
    exact add_le_add ((a.lip t).norm_sub_le _ _)
      (by rw [norm_smul,Real.norm_of_nonneg a.safe.loss])
  apply le_trans _ (add_le_add_left e ((∫ y, b y ∂Species.μ) * ‖E‖))
  rw [L1.norm_eq_integral_norm,← integral_mul_const,
    ← integral_add (L1.integrable_coeFn J).norm (ib.mul_const _)]
  apply integral_mono_ae iw.abs ((L1.integrable_coeFn J).norm.add (ib.mul_const _))
  filter_upwards [eq,ode,Lp.coeFn_sub (G t U) (G t V),Lp.coeFn_sub U V,
    Lp.coeFn_smul ρ (U-V),Lp.coeFn_sub (G t U-G t V) (ρ • (U-V))] with y d h f g i j
  have s : w y = J y - electric Y q t E y := by
    unfold J
    rw [d,h,j,Pi.sub_apply,i,Pi.smul_apply,g,Pi.sub_apply,f,Pi.sub_apply,smul_eq_mul]
    ring
  simp only [s,Pi.add_apply,Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add le_rfl (eb _ _ _))
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
