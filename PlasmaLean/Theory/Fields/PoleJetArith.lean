/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetForms
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Ring.Parity

/-!
# The arithmetic of the pole test

Given the three identities of `PoleJetForms` (proved by the grid certificates in the on-demand
module `PoleJetCore`), **`pole_zero_imp`**: for `L, j, k ≥ 1`, if both pole coefficients vanish
then `j = 1` and `k = 1`. The factor `B` of `c₀` is positive for `k ≥ 2` and equals `4j(j−1)` for
`k = 1`; on the family `Lk = 2L + 2j + 2`, `32 c₁ = R₀` is a product of positive factors.

Part of Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

theorem form0_int (T : ℕ) (L j k : ℤ) : form0 (ringOps ℤ) ⟨T, L, j, k⟩ =
    K0 * L * k * (L + 1) ^ 8 * (L + 2) ^ 2 *
      ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) * (-(L * k - 2 * L - 2 * j - 2)) *
      ((k - 1) * (L ^ 2 * k - 4 * L * j + 4 * L) + 4 * j * (j - 1)) := by
  simp [form0, formT, formB, Ops.prod, Ops.pow, Ops.sub, ringOps, List.range_succ]
  ring

theorem formR0_int (T : ℕ) (L j k : ℤ) : formR0 (ringOps ℤ) ⟨T, L, j, k⟩ =
    K1 * L * L * k * k * (L + 1) ^ 8 * (L + 2) ^ 3 *
      ((k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) *
      (2 * L ^ 4 * k + 2 * L ^ 4 + 9 * L ^ 3 * k + 18 * L ^ 3 + L ^ 2 * k ^ 2 + 19 * L ^ 2 * k +
        36 * L ^ 2 + 2 * L * k ^ 2 + 22 * L * k + 28 * L + 8 * k + 8) := by
  simp [formR0, formQ, Ops.evalTerms, Ops.prod, Ops.pow, Ops.sum, ringOps, List.range_succ]
  ring

theorem formR0_ne (T : ℕ) (L j k : ℤ) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    formR0 (ringOps ℤ) ⟨T, L, j, k⟩ ≠ 0 := by
  rw [formR0_int]
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, L = a + 1 := ⟨(L - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = b + 1 := ⟨(k - 1).toNat, by omega⟩
  have : (0 : ℤ) < K1 := by norm_num [K1]
  positivity

/-- **The pole test.** If the three identities hold at every integer point, then for
`L, j, k ≥ 1` the vanishing of both pole coefficients forces `j = 1` and `k = 1`. -/
theorem pole_zero_imp
    (hc : ∀ L j k : ℤ, (check (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0 ∧
      (check (ringOps ℤ) ⟨6, L, j, k⟩).2.1 = 0 ∧ (check (ringOps ℤ) ⟨6, L, j, k⟩).2.2 = 0)
    {L j k : ℤ} (hL : 1 ≤ L) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h0 : (pole (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0) (h1 : (pole (ringOps ℤ) ⟨6, L, j, k⟩).2 = 0) :
    j = 1 ∧ k = 1 := by
  have e0 := (hc L j k).1
  change (ringOps ℤ).sub (pole (ringOps ℤ) ⟨6, L, j, k⟩).1 (form0 (ringOps ℤ) ⟨6, L, j, k⟩) = 0
    at e0
  rw [h0, form0_int] at e0
  simp only [Ops.sub, ringOps] at e0
  have hL0 : (0 : ℤ) < L := by omega
  have hk0 : (0 : ℤ) < k := by omega
  have hX : (0 : ℤ) < L * k * (L + 1) ^ 8 * (L + 2) ^ 2 *
      ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6)) := by positivity
  have hK : K0 ≠ 0 := by norm_num [K0]
  have e0' : K0 * (L * k * (L + 1) ^ 8 * (L + 2) ^ 2 *
      ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6))) *
      ((L * k - 2 * L - 2 * j - 2) *
        ((k - 1) * (L ^ 2 * k - 4 * L * j + 4 * L) + 4 * j * (j - 1))) = 0 := by
    linear_combination e0
  rcases mul_eq_zero.1 e0' with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hK
    · exact absurd h hX.ne'
  rcases mul_eq_zero.1 h with ht | hB
  · -- on the family `Lk = 2L + 2j + 2`, `32 c₁ = R₀ ≠ 0`
    exfalso
    rcases Int.even_or_odd L with ⟨M, hM⟩ | ⟨M, hM⟩
    · have eE := (hc M 0 k).2.1
      have hj' : j = M * k - 2 * M - 1 := by subst hM; linarith
      have hpar : famE (ringOps ℤ) ⟨6, M, 0, k⟩ = ⟨6, L, j, k⟩ := by
        rw [hj', show L = 2 * M by omega]; rfl
      change (ringOps ℤ).sub ((ringOps ℤ).mul ((ringOps ℤ).int 32)
        (pole (ringOps ℤ) (famE (ringOps ℤ) ⟨6, M, 0, k⟩)).2)
        (formR0 (ringOps ℤ) (famE (ringOps ℤ) ⟨6, M, 0, k⟩)) = 0 at eE
      rw [hpar, h1] at eE
      change (32 : ℤ) * 0 + -formR0 (ringOps ℤ) ⟨6, L, j, k⟩ = 0 at eE
      exact formR0_ne 6 L j k hL hk (by linarith)
    · have hev : Even (L * k) := ⟨L + j + 1, by linarith⟩
      obtain ⟨K, hK'⟩ : Even k := by
        rcases Int.even_mul.1 hev with h | h
        · exact absurd h (Int.not_even_iff_odd.2 ⟨M, hM⟩)
        · exact h
      have eO := (hc L 0 K).2.2
      have hj' : j = L * K - L - 1 := by subst hK'; linarith
      have hpar : famO (ringOps ℤ) ⟨6, L, 0, K⟩ = ⟨6, L, j, k⟩ := by
        rw [hj', show k = 2 * K by omega]; rfl
      change (ringOps ℤ).sub ((ringOps ℤ).mul ((ringOps ℤ).int 32)
        (pole (ringOps ℤ) (famO (ringOps ℤ) ⟨6, L, 0, K⟩)).2)
        (formR0 (ringOps ℤ) (famO (ringOps ℤ) ⟨6, L, 0, K⟩)) = 0 at eO
      rw [hpar, h1] at eO
      change (32 : ℤ) * 0 + -formR0 (ringOps ℤ) ⟨6, L, j, k⟩ = 0 at eO
      exact formR0_ne 6 L j k hL hk (by linarith)
  · -- `B = 0`
    rcases eq_or_lt_of_le hk with hk1 | hk2
    · subst hk1
      refine ⟨?_, rfl⟩
      clear e0 e0' h hX h0 h1 hc
      have : j * (j - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> omega
    · exfalso
      clear e0 e0' h hX h0 h1 hc
      have hB' : (k - 1) * (L ^ 2 * k - 4 * L * j + 4 * L) + 4 * j * (j - 1) =
          (2 * j - 1 - L * (k - 1)) ^ 2 + L * (L + 2) * (k - 1) - 1 := by ring
      have h3 : 3 ≤ L * (L + 2) := by nlinarith
      have h4 : 3 * 1 ≤ L * (L + 2) * (k - 1) :=
        mul_le_mul h3 (by omega) (by norm_num) (by omega)
      rw [hB'] at hB
      linarith [sq_nonneg (2 * j - 1 - L * (k - 1))]

end PlasmaLean.Fields.PoleJet
