/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenError

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

/-- Data in one extracted chart. The last condition records the excess
at bad vertices in a bounded translated box after smoothing. -/
def Excess (T ε : ℝ) : Prop :=
  ∃ (a : ℕ → Field) (E : ℕ → ℝ → Space → ℝ) (W : ℕ → Space × ℝ → ℝ)
    (C B M R : ℝ), 0 ≤ C ∧ 0 ≤ M ∧ (∀ j, Retarded (a j) T C (E j)) ∧
    (∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) ∧ Split T M W E ∧
    (∀ r δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ᵐ q ∂volume.restrict (closedBall (0 : Space) r ×ˢ Icc 0 T),
        |Lateral.discrepancy (W j) q| ≤ δ) ∧
    ∃ᶠ j in atTop, ∃ᶠ t in ae (times T), ∃ μ : Measure Space, Field.Kernel μ 0 R ∧
      ε < ∫ y, (a j).f t y ∂μ

theorem no_excess {T ε : ℝ} (pt : 0 ≤ T) (pe : 0 < ε) : ¬Excess T ε := by
  rintro ⟨a,E,W,C,B,M,R,pc,pm,r,b,d,h,f⟩
  have l := smooth_limit pt pc r (d.local_error pm h) b R ε pe
  obtain ⟨j,hj,m⟩ := (f.and_eventually l).exists
  obtain ⟨t,⟨μ,k,q⟩,u⟩ := (hj.and_eventually m).exists
  exact q.not_ge (u μ k)

variable {τ S P P₀ Q B K : ℝ} {t : ℕ → ℝ} {e : ℕ → ℝ → ℝ}

/-- A sequence of first hits is impossible. The extraction assumption is
the spatial compactness step, conditional on a positive excess. -/
theorem no_hit (pos : 0 < τ) (lim : Tendsto t atTop (𝓝 τ))
    (pq : 0 ≤ Q) (pb : 0 ≤ B) (large : P₀ + Q*(S*B) < P)
    (time : ∀ j, t j ≤ S) (hit : ∀ j, P ≤ P₀ + Q*(∫ s in (0:ℝ)..t j, e j s))
    (i : ∀ j, IntegrableOn (e j) (Icc 0 (t j)))
    (cap : ∀ j, ∀ᵐ s ∂times (t j), e j s ≤ K)
    (extract : ∀ T ∈ Ioo 0 τ, ∀ δ : ℝ, 0 < δ →
      (∃ᶠ j in atTop, ∃ᶠ s in ae (times T), B + δ < e j s) → Excess T δ) :
    False := by
  have upper (T : ℝ) (ht : T ∈ Ioo 0 τ) (δ : ℝ) (pd : 0 < δ) :
      ∀ᶠ j in atTop, ∀ᵐ s ∂times T, e j s ≤ B+δ := by
    by_contra! h
    exact no_excess ht.1.le pd (extract T ht δ pd h)
  have early (T : ℝ) (ht : T ∈ Ioo 0 τ) :
      P ≤ P₀ + Q*(S*(B+(τ-T))+(τ-T)*K) := by
    have l : Tendsto (fun j => P₀+Q*(S*(B+(τ-T))+(t j-T)*K)) atTop
        (𝓝 (P₀+Q*(S*(B+(τ-T))+(τ-T)*K))) := by
      exact (((((lim.sub_const T).mul_const K).const_add (S*(B+(τ-T)))).const_mul Q).const_add P₀)
    apply ge_of_tendsto l
    filter_upwards [lim.eventually (lt_mem_nhds ht.2),upper T ht _ (sub_pos.mpr ht.2)]
      with j tj u
    have a := ht.1.le
    have b : T ≤ t j := tj.le
    have h := hit j
    have l₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le a).mpr
      ((i j).mono_set (Icc_subset_Icc_right b))
    have l₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le b).mpr
      ((i j).mono_set (Icc_subset_Icc_left a))
    rw [← intervalIntegral.integral_add_adjacent_intervals l₁ l₂] at h
    refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) pq) _)
    · have m := intervalIntegral.integral_mono_ae_restrict a l₁
        (intervalIntegrable_const (c := B+(τ-T))) u
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at m
      exact m.trans (mul_le_mul_of_nonneg_right (b.trans (time j))
        (add_nonneg pb (sub_nonneg.mpr ht.2.le)))
    have m := intervalIntegral.integral_mono_ae_restrict b l₂
      (intervalIntegrable_const (c := K))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left a) (cap j))
    rwa [intervalIntegral.integral_const,smul_eq_mul] at m
  have l : Tendsto (fun T => P₀ + Q*(S*(B+(τ-T))+(τ-T)*K)) (𝓝[<] τ)
      (𝓝 (P₀ + Q*(S*B))) := by
    simpa using (show Continuous (fun T => P₀ + Q*(S*(B+(τ-T))+(τ-T)*K)) by
      fun_prop).continuousWithinAt (s := Iio τ) (x := τ) |>.tendsto
  exact large.not_ge (ge_of_tendsto l (eventually_of_mem (Ioo_mem_nhdsLT pos) early))

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
