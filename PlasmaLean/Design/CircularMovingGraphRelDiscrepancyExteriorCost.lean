/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorLift
public import PlasmaLean.Design.CircularMovingGraphRelExteriorMoment

/-! # Squared cost of the residual on a homogeneous cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species Metric RelFiber
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Pulse.Exterior

variable {Y : Pulse.Exterior.Profile}
theorem electric_square (q : Fin 6 → ℝ) (cy : ∀ i, ContDiff ℝ 1 (Y i))
    (sy : ∀ i, HasCompactSupport (Y i)) :
    ∃ b : Species.Momentum → ℝ, Integrable (fun y => b y ^ 2) Species.μ ∧ (∀ y, 0 ≤ b y) ∧
      ∀ t E y, |Pulse.Exterior.electric Y q t E y| ≤ b y * ‖E‖ := by
  choose C c using fun i => ((sy i).fderiv ℝ).exists_bound_of_continuous
    ((cy i).continuous_fderiv (by simp))
  let K := ⋃ i, (fun z : ℝ × Space => (i,z.2)) '' tsupport (fderiv ℝ (Y i))
  have k : IsCompact K := isCompact_iUnion fun i =>
    ((sy i).fderiv ℝ).isCompact.image (continuous_const.prodMk continuous_snd)
  let b := K.indicator (fun _ => ‖C‖ * ‖q‖)
  refine ⟨b,?_,
    fun y => indicator_nonneg (fun _ _ => by positivity) y,?_⟩
  · have m : MemLp b 2 Species.μ := memLp_indicator_const 2 k.measurableSet.nullMeasurableSet _ (.inr k.measure_lt_top.ne)
    exact (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
  intro t E y
  by_cases hy : y ∈ K
  · simp only [b,indicator_of_mem hy]
    unfold Pulse.Exterior.electric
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
    simp [Pulse.Exterior.electric,z,b,hy]

variable {q : Fin 6 → ℝ} {L ρ : ℝ} {G : ℝ → Cell → Cell}

theorem residual_cost (a : Lift L G) (ρ : ℝ) (q : Fin 6 → ℝ)
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i)) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ {t : ℝ} {U V : Cell},
      MemLp (⇑U) 2 Species.μ → MemLp (⇑V) 2 Species.μ → confined L U → confined L V →
      (∀ᵐ y ∂Species.μ, dt Y t y = G t V y - ρ * V y) →
      ∀ {E : Space} {w : Species.Momentum → ℝ},
      (∀ᵐ y ∂Species.μ, w y = G t U y - ρ * U y - (dt Y t y + Pulse.Exterior.electric Y q t E y)) →
      ∀ {H : Species.Momentum → ℝ}, Integrable H Species.μ →
      (∀ᵐ y ∂Species.μ, H y ≤ w y ^ 2) →
      (∫ y, H y ∂Species.μ) ≤ K * (∫ y, (U y - V y)^2 ∂Species.μ) + C * ‖E‖^2 := by
  obtain ⟨k,p,h⟩ := a.estimate
  obtain ⟨b,j,_,g⟩ := electric_square q cy sy
  refine ⟨3*(k+ρ^2),3*(∫ y, b y ^ 2 ∂Species.μ),by positivity,
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro t U V mu mv u v ode E w e H i he
  obtain ⟨f,l⟩ := h t mu mv u v
  have d : Integrable (fun y => (U y - V y)^2) Species.μ :=
    (memLp_two_iff_integrable_sq (mu.sub mv).aestronglyMeasurable).mp (mu.sub mv)
  rw [mul_add,add_mul,mul_assoc 3 k]
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 3))
    le_rfl) le_rfl)
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_mul_const,
    ← integral_add (f.const_mul _) (d.const_mul _)]
  erw [← integral_add ((f.const_mul 3).add (d.const_mul (3*ρ^2))) ((j.const_mul 3).mul_const (‖E‖^2))]
  apply integral_mono_ae i (((f.const_mul 3).add (d.const_mul (3*ρ^2))).add ((j.const_mul 3).mul_const (‖E‖^2)))
  filter_upwards [e,he,ode] with y hy hh hd
  refine hh.trans ?_
  rw [hy,hd]
  have ee := sq_le_sq.mpr ((g t E y).trans (le_abs_self _))
  simp only [Pi.add_apply]
  nlinarith only [ee,sq_nonneg ((G t U y-G t V y) + ρ*(U y-V y)),
    sq_nonneg ((G t U y-G t V y) + Pulse.Exterior.electric Y q t E y),
    sq_nonneg (ρ*(U y-V y) - Pulse.Exterior.electric Y q t E y)]
