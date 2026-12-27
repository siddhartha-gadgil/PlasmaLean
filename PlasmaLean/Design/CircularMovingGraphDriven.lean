/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenStop

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

open Lateral

theorem of_windows {T ε v : ℝ} {a : ℕ → Field} {E : ℕ → ℝ → Space → ℝ}
    {W : ℕ → Space × ℝ → ℝ} {C B M R : ℝ}
    (pc : 0 ≤ C) (pm : 0 ≤ M) (r : ∀ j, Retarded (a j) T C (E j))
    (b : ∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) (d : Split T M W E)
    (hv : v < 1) (m : ∀ j, Measurable (W j)) (p : ∀ j q, 0 ≤ W j q)
    (localize : ∀ l : ℝ, ∃ Z : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ x ∈ closedBall (0:Space) l, Window T v Z δ (W j) x)
    (bad : ∃ᶠ j in atTop, ∃ᶠ t in ae (times T), ∃ μ : Measure Space,
      Field.Kernel μ 0 R ∧ ε < ∫ y, (a j).f t y ∂μ) : Excess T ε := by
  refine ⟨a,E,W,C,B,M,R,pc,pm,r,b,d,?_,bad⟩
  intro l
  obtain ⟨Z,u⟩ := localize l
  exact Lateral.uniform measurableSet_closedBall hv m p u

/-- Compactness of the hitting times, positivity of the limit from the
fixed-cap bound, and exclusion of any sequence reaching the cap. -/
theorem fixed_cap {S P P₀ Q B K : ℝ} {t : ℕ → ℝ} {e : ℕ → ℝ → ℝ}
    (pq : 0 ≤ Q) (pb : 0 ≤ B) (large : P₀ + Q*(S*B) < P)
    (time : ∀ j, t j ∈ Icc 0 S)
    (i : ∀ j, IntegrableOn (e j) (Icc 0 (t j)))
    (cap : ∀ j, ∀ᵐ s ∂times (t j), e j s ≤ K)
    (extract : ∀ n : ℕ → ℕ, StrictMono n → ∀ τ : ℝ, Tendsto (t ∘ n) atTop (𝓝 τ) →
      ∀ T ∈ Ioo 0 τ, ∀ δ : ℝ, 0 < δ →
      (∃ᶠ j in atTop, ∃ᶠ s in ae (times T), B + δ < e (n j) s) → Excess T δ) :
    ∀ᶠ j in atTop, P₀ + Q*(∫ s in (0:ℝ)..t j, e j s) < P := by
  by_contra! bad
  obtain ⟨u,hu,h⟩ := extraction_of_frequently_atTop bad
  obtain ⟨τ,hτ,n,hn,l⟩ := isCompact_Icc.tendsto_subseq (fun j => time (u j))
  have pos : 0 < τ := by
    by_contra! h0
    have bnd : P ≤ P₀ + Q*(τ*K) := by
      apply ge_of_tendsto ((l.mul_const K).const_mul Q |>.const_add P₀)
      filter_upwards with j
      have tj := (time (u (n j))).1
      have f := intervalIntegral.integral_mono_ae_restrict tj
        ((intervalIntegrable_iff_integrableOn_Icc_of_le tj).mpr (i _))
        (intervalIntegrable_const (c := K)) (cap (u (n j)))
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at f
      exact (h (n j)).trans (add_le_add_right (mul_le_mul_of_nonneg_left f pq) _)
    rw [le_antisymm h0 hτ.1,zero_mul,mul_zero,add_zero] at bnd
    exact large.not_ge (bnd.trans (le_add_of_nonneg_right
      (mul_nonneg pq (mul_nonneg (hτ.1.trans hτ.2) pb))))
  exact no_hit (e := e ∘ u ∘ n) pos l pq pb large (fun j => (time _).2)
    (fun j => h (n j)) (fun j => i _) (fun j => cap _) (extract _ (hu.comp hn) τ l)

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
