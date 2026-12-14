/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSLinearSystem

/-!
# The sharp constant `μ_* = min_{|u| = 1} ‖M u‖_∞` for a `3 × 3` matrix

For a matrix `M` with rows `r₀, r₁, r₂` put `μ(u) = max_k |r_k · u|` (`muOf`). If `N = M⁻¹` and
the columns of `N` have pairwise non-negative inner products, then the minimum of `μ` on unit
vectors is `(‖N 𝟙‖)⁻¹`, attained at `u = N 𝟙 / ‖N 𝟙‖` (`isLeast_muOf`).

Proof: with `v = M u`, `u = N v` and
`|u|² = Σ_{k,l} v_k v_l (n_k · n_l) ≤ μ(u)² Σ_{k,l} n_k · n_l = μ(u)² ‖N 𝟙‖²`
(exterior-rigidity paper, eq. [sharp]: the maximum of the convex function `‖N v‖` on the cube
`‖v‖_∞ ≤ 1` is at a vertex, here `±𝟙`).
-/

open scoped RealInnerProductSpace

public section
noncomputable section

namespace PlasmaLean.Fields.RankJet
open PlasmaLean.Fields PlasmaLean.Fields.QSLinear WithLp

/-- `μ(u) = max_k |r_k · u|`. -/
@[expose] def muOf (r0 r1 r2 u : Space) : ℝ := max |⟪r0, u⟫| (max |⟪r1, u⟫| |⟪r2, u⟫|)

/-- **The sharp constant.** Let `r_k = (m k 0, m k 1, m k 2)` and let `n` be a two-sided inverse
of `m` whose columns have pairwise non-negative inner products. Then the least value of `μ` on
unit vectors is `(√S)⁻¹`, `S = ‖N 𝟙‖² = Σ_i (Σ_k n i k)²`. -/
theorem isLeast_muOf {m n : Fin 3 → Fin 3 → ℝ} {r0 r1 r2 : Space}
    (hr0 : r0 = toLp 2 ![m 0 0, m 0 1, m 0 2]) (hr1 : r1 = toLp 2 ![m 1 0, m 1 1, m 1 2])
    (hr2 : r2 = toLp 2 ![m 2 0, m 2 1, m 2 2])
    (hNM : ∀ i j, ∑ k, n i k * m k j = if i = j then 1 else 0)
    (hMN : ∀ i j, ∑ k, m i k * n k j = if i = j then 1 else 0)
    (hG : ∀ k l, 0 ≤ ∑ i, n i k * n i l) :
    IsLeast {μ | ∃ u : Space, ‖u‖ = 1 ∧ μ = muOf r0 r1 r2 u}
      (Real.sqrt (∑ i, (∑ k, n i k) ^ 2))⁻¹ := by
  set c : Fin 3 → ℝ := fun i => ∑ k, n i k with hc
  set S := ∑ i, c i ^ 2 with hSdef
  have hMc : ∀ k, ∑ j, m k j * c j = 1 := fun k => by
    calc ∑ j, m k j * c j = ∑ j, ∑ l, m k j * n j l := by simp [hc, Finset.mul_sum]
      _ = ∑ l, ∑ j, m k j * n j l := Finset.sum_comm
      _ = ∑ l, if k = l then (1 : ℝ) else 0 := Finset.sum_congr rfl fun l _ => hMN k l
      _ = 1 := by simp
  have hS : 0 < S := by
    have hc0 : c ≠ 0 := fun h0 => by
      have := hMc 0
      simp [h0] at this
    rcases Function.ne_iff.mp hc0 with ⟨i, hi⟩
    have h1 : 0 < c i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun j _ => sq_nonneg (c j))
      (Finset.mem_univ i))
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hsqpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hrow : ∀ u : Space, ⟪r0, u⟫ = ∑ j, m 0 j * u j ∧ ⟪r1, u⟫ = ∑ j, m 1 j * u j ∧
      ⟪r2, u⟫ = ∑ j, m 2 j * u j := fun u => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hr0, hr1, hr2, inner_coords, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · -- attained at `u = c / √S`
    set u0 : Space := toLp 2 ![c 0 / Real.sqrt S, c 1 / Real.sqrt S, c 2 / Real.sqrt S]
      with hu0
    have hu0i : ∀ j, u0 j = c j / Real.sqrt S := fun j => by
      fin_cases j <;> simp [hu0]
    have hv : ∀ k, ∑ j, m k j * u0 j = (Real.sqrt S)⁻¹ := fun k => by
      simp_rw [hu0i, mul_div_assoc', ← Finset.sum_div, hMc k, one_div]
    refine ⟨u0, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hu0i, div_pow, hsq, ← Finset.sum_div, ← hSdef]
      rw [one_pow, div_self hS.ne']
    · obtain ⟨h0, h1, h2⟩ := hrow u0
      rw [muOf, h0, h1, h2, hv 0, hv 1, hv 2, max_self, max_self,
        abs_of_pos (inv_pos.mpr hsqpos)]
  · -- the lower bound
    rintro μ ⟨u, hu, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hrow u
    set v : Fin 3 → ℝ := fun k => ∑ j, m k j * u j with hvdef
    set μ := muOf r0 r1 r2 u with hμ
    have hvμ : ∀ k, |v k| ≤ μ := fun k => by
      fin_cases k
      · change |∑ j, m 0 j * u j| ≤ _; rw [← h0]; exact le_max_left _ _
      · change |∑ j, m 1 j * u j| ≤ _; rw [← h1]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · change |∑ j, m 2 j * u j| ≤ _; rw [← h2]
        exact (le_max_right _ _).trans (le_max_right _ _)
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hvμ 0)
    -- `u = N v`
    have hu_i : ∀ i, u i = ∑ k, n i k * v k := fun i => by
      calc u i = ∑ j, (if i = j then (1 : ℝ) else 0) * u j := by simp
        _ = ∑ j, (∑ k, n i k * m k j) * u j :=
          Finset.sum_congr rfl fun j _ => by rw [hNM i j]
        _ = ∑ k, n i k * v k := by
          simp only [hvdef, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    set Gm : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, n i k * n i l with hGm
    have hnorm : (1 : ℝ) = ∑ k, ∑ l, v k * v l * Gm k l := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs, hu_i] at h1
      rw [← h1]
      simp only [hGm, Fin.sum_univ_three]
      ring
    have hGS : ∑ k, ∑ l, Gm k l = S := by
      simp only [hGm, hSdef, hc, Fin.sum_univ_three]; ring
    have hle : ∑ k, ∑ l, v k * v l * Gm k l ≤ ∑ k, ∑ l, μ ^ 2 * Gm k l :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
        refine mul_le_mul_of_nonneg_right ?_ (hG k l)
        calc v k * v l ≤ |v k * v l| := le_abs_self _
          _ = |v k| * |v l| := abs_mul _ _
          _ ≤ μ * μ := mul_le_mul (hvμ k) (hvμ l) (abs_nonneg _) hμ0
          _ = μ ^ 2 := by ring
    have h1 : 1 ≤ μ ^ 2 * S := by
      have e : ∑ k, ∑ l, μ ^ 2 * Gm k l = μ ^ 2 * S := by
        rw [← hGS, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
      linarith
    have h2 : 1 ≤ (μ * Real.sqrt S) ^ 2 := by rw [mul_pow, hsq]; exact h1
    have h3 : 1 ≤ μ * Real.sqrt S := by
      nlinarith [mul_nonneg hμ0 hsqpos.le]
    rw [inv_le_iff_one_le_mul₀ hsqpos]
    linarith [mul_comm μ (Real.sqrt S)]

end PlasmaLean.Fields.RankJet
