/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEhrling

/-! # Interpolation through the pressure pairing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace



variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X]


theorem pressure_interpolation (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, x ≠ 0 → 0 < A x x)
    (ca : ∀ x, Continuous (A x)) (cb : ∀ x, Continuous (B x))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (T : X →L[ℝ] Y) (compact : IsCompactOperator T)
    (mass : ∀ x z, B x (T z) = B z (T x))
    (load : ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (B x y)^2 ≤ C * A x x)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, b * ‖T x‖^2 ≤ ‖x‖^2 / 2 + C * A x x := by
  obtain ⟨H,n,d,c,J,_,dense,gram⟩ := gram_completion_dense A symm pos
  have cj : Continuous J := by
    apply J.continuous_of_seq_closed_graph
    intro u x y hx hy
    have e (v : H) : ⟪y,v⟫ = ⟪J x,v⟫ := by
      apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id')
        (continuous_const.inner continuous_id')) (dense v)
      rintro _ ⟨z,rfl⟩
      change ⟪y,J z⟫ = ⟪J x,J z⟫
      rw [← gram]
      apply tendsto_nhds_unique (hy.inner tendsto_const_nhds)
      simp only [Function.comp_def,← gram]
      exact ((ca z).tendsto x).comp hx
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,e,sub_self]
  let S : X →L[ℝ] H := ⟨J,cj⟩
  have zero (u : ℕ → X) (_ : ∀ n, ‖u n‖ = 1) (y : Y)
      (hi : Tendsto (T ∘ u) atTop (𝓝 y)) (lo : Tendsto (S ∘ u) atTop (𝓝 0)) :
      y = 0 := by
    apply sep
    intro x
    obtain ⟨C,_,h⟩ := load (T x)
    have h₁ := (((cb x).tendsto y).comp hi).pow 2
    have h₂ := (lo.inner lo).const_mul C
    have le : (B x y)^2 ≤ C * ⟪(0 : H),(0 : H)⟫ := by
      apply le_of_tendsto_of_tendsto h₁ h₂
      filter_upwards with k
      change (B x (T (u k)))^2 ≤ C * ⟪J (u k),J (u k)⟫
      rw [mass,← gram]
      exact h _
    simpa using le
  obtain ⟨C,hC,bound⟩ := ehrling_limit_sq compact zero b hb
  refine ⟨C,hC,fun x => ?_⟩
  rw [gram,real_inner_self_eq_norm_sq]
  exact bound x

end PlasmaLean.Circular.Construction.Flow.Persist
