/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGalerkinEquilibrium

/-! # Absorbing a compact lower-order term in an energy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology Metric

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Y} {S : X →L[ℝ] Z} {U : Y →L[ℝ] Z}

/-- Only limits of normalized sequences are relevant for the interpolation estimate. -/
theorem ehrling_limit (compact : IsCompactOperator T)
    (zero : ∀ u : ℕ → X, (∀ n, ‖u n‖ = 1) → ∀ y,
      Tendsto (T ∘ u) atTop (𝓝 y) → Tendsto (S ∘ u) atTop (𝓝 0) → y = 0)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ ε * ‖x‖ + C * ‖S x‖ := by
  by_contra! bad
  obtain ⟨φ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (n : ℕ) : ∃ x, ‖x‖ = 1 ∧ ε < ‖T x‖ ∧ ‖S x‖ ≤ φ n := by
    have pn := pos n
    obtain ⟨x,h⟩ := bad ((‖T‖+1)/φ n) (by positivity)
    have ne : x ≠ 0 := by rintro rfl; simp at h
    have px := norm_pos_iff.mpr ne
    refine ⟨‖x‖⁻¹ • x,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ px.ne']
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),lt_inv_mul_iff₀ px,mul_comm]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ px]
      have hi := lt_of_lt_of_le h (T.le_opNorm x)
      have sl : (‖T‖+1)/φ n * ‖S x‖ < (‖T‖+1) * ‖x‖ := by nlinarith
      rw [div_mul_eq_mul_div,div_lt_iff₀ pn,mul_assoc] at sl
      exact (lt_of_mul_lt_mul_left sl (by positivity)).le
  choose u unit large small using ex
  have lo : Tendsto (S ∘ u) atTop (𝓝 0) := squeeze_zero_norm small lim
  obtain ⟨K,ck,inc⟩ := compact.image_closedBall_subset_compact 1
  obtain ⟨y,_,σ,mono,high⟩ := ck.tendsto_subseq (x := T ∘ u)
    (fun n => inc ⟨u n,by simp [unit],rfl⟩)
  have eq := zero (u ∘ σ) (fun n => unit _) y high (lo.comp mono.tendsto_atTop)
  have ge : ε ≤ ‖y‖ := ge_of_tendsto high.norm (Eventually.of_forall fun n => (large (σ n)).le)
  rw [eq,norm_zero] at ge
  exact pe.not_ge ge

theorem ehrling (compact : IsCompactOperator T) (inj : Function.Injective U)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ ε * ‖x‖ + C * ‖U (T x)‖ := by
  apply ehrling_limit (S := U.comp T) compact _ pe
  intro u _ y hi lo
  apply inj
  rw [map_zero]
  exact tendsto_nhds_unique ((U.continuous.tendsto y).comp hi) lo

theorem ehrling_limit_sq (compact : IsCompactOperator T)
    (zero : ∀ u : ℕ → X, (∀ n, ‖u n‖ = 1) → ∀ y,
      Tendsto (T ∘ u) atTop (𝓝 y) → Tendsto (S ∘ u) atTop (𝓝 0) → y = 0)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, b * ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 / 2 + C * ‖S x‖ ^ 2 := by
  rcases hb.eq_or_lt with h|h
  · subst b
    exact ⟨0,le_rfl,fun x => by simp; positivity⟩
  let ε := (2 * Real.sqrt b)⁻¹
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨C,_,bound⟩ := ehrling_limit compact zero pe
  refine ⟨2*b*C^2,by positivity,fun x => ?_⟩
  have coef : 2*b*ε^2 = 1/2 := by
    unfold ε
    rw [inv_pow,mul_pow,Real.sq_sqrt hb]
    field_simp
  calc
    _ ≤ b * (ε * ‖x‖ + C * ‖S x‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound x) _) hb
    _ ≤ b * (2 * (ε * ‖x‖)^2 + 2 * (C * ‖S x‖)^2) := by
      apply mul_le_mul_of_nonneg_left _ hb
      nlinarith [sq_nonneg (ε * ‖x‖ - C * ‖S x‖)]
    _ = _ := by linear_combination ‖x‖^2 * coef

theorem ehrling_sq (compact : IsCompactOperator T) (inj : Function.Injective U)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, b * ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 / 2 + C * ‖U (T x)‖ ^ 2 := by
  apply ehrling_limit_sq (S := U.comp T) compact _ b hb
  intro u _ y hi lo
  apply inj
  rw [map_zero]
  exact tendsto_nhds_unique ((U.continuous.tendsto y).comp hi) lo

end PlasmaLean.Circular.Construction.Flow.Persist
