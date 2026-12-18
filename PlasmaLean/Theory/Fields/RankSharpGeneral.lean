/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.RankSharp

/-!
# The sharp constant for every invertible `3 × 3` matrix (manuscript, Proposition 5.2)

For an invertible matrix `M` with rows `r₀, r₁, r₂` and inverse `N`,
`min_{|u|₂ = 1} max_k |r_k · u| = 1 / max_{σ ∈ {±1}³} |N σ|₂` (`isLeast_muOf_general`).
`RankSharp.isLeast_muOf` is the special case in which the maximum is at `σ = 𝟙`.

Proof (exterior-rigidity manuscript, Proposition 5.2; handoff brief, p. 7): with `v = M u`,
`u = N v` lies in `μ(u)` times the image under `N` of the cube `‖v‖_∞ ≤ 1`; the convex function
`v ↦ |N v|²` attains its maximum on the cube at a vertex (`exists_vertex_ge`, one coordinate at a
time, each coordinate lying on the segment between its two extreme values). The minimum is attained
at `u = N σ / |N σ|` for a maximising vertex `σ`. The Euclidean input norm and the maximum output
norm are kept apart throughout.
-/

open scoped RealInnerProductSpace

public section
noncomputable section

namespace PlasmaLean.Fields.RankJet
open PlasmaLean.Fields PlasmaLean.Fields.QSLinear WithLp

/-- The sign `±1` of a Boolean. -/
@[expose] def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- **One coordinate at a time.** A convex function on `ℝ³` at a point with `|v k| ≤ t` is at most
its value at one of the two points with `k`-th coordinate replaced by `±t`. -/
theorem exists_update_ge {f : (Fin 3 → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f) {t : ℝ}
    {v : Fin 3 → ℝ} (k : Fin 3) (hk : |v k| ≤ t) :
    ∃ b : Bool, f v ≤ f (Function.update v k (t * sgn b)) := by
  rcases (abs_nonneg (v k)).trans hk |>.eq_or_lt with ht | ht
  · subst ht
    have hv : v k = 0 := abs_nonpos_iff.1 hk
    refine ⟨true, le_of_eq ?_⟩
    rw [zero_mul, ← hv, Function.update_eq_self]
  · have hseg : v ∈ segment ℝ (Function.update v k (t * sgn false))
        (Function.update v k (t * sgn true)) := by
      refine ⟨(t - v k) / (2 * t), (t + v k) / (2 * t), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith [le_abs_self (v k)]) (by linarith)
      · exact div_nonneg (by linarith [neg_abs_le (v k)]) (by linarith)
      · field_simp; ring
      · funext j
        by_cases hj : j = k
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, sgn,
            Bool.false_eq_true, ite_false, ite_true]
          field_simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hj, smul_eq_mul]
          field_simp; ring
    have h := hf.le_on_segment (Set.mem_univ _) (Set.mem_univ _) hseg
    rcases le_total (f (Function.update v k (t * sgn false)))
        (f (Function.update v k (t * sgn true))) with hle | hle
    · exact ⟨true, h.trans (max_le hle le_rfl)⟩
    · exact ⟨false, h.trans (max_le le_rfl hle)⟩

/-- **A convex function on a cube is maximised at a vertex.** -/
theorem exists_vertex_ge {f : (Fin 3 → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f) {t : ℝ}
    {v : Fin 3 → ℝ} (hv : ∀ k, |v k| ≤ t) :
    ∃ σ : Fin 3 → Bool, f v ≤ f (fun k => t * sgn (σ k)) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (hv 0)
  have habs : ∀ b, |t * sgn b| ≤ t := fun b => by rw [abs_mul, abs_sgn, abs_of_nonneg ht, mul_one]
  have hupd : ∀ (w : Fin 3 → ℝ), (∀ k, |w k| ≤ t) → ∀ (j : Fin 3) (b : Bool) (k : Fin 3),
      |Function.update w j (t * sgn b) k| ≤ t := fun w hw j b k => by
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; exact habs b
    · rw [Function.update_of_ne hk]; exact hw k
  obtain ⟨b0, h0⟩ := exists_update_ge hf 0 (hv 0)
  set v1 := Function.update v 0 (t * sgn b0)
  have hv1 := hupd v hv 0 b0
  obtain ⟨b1, h1⟩ := exists_update_ge hf 1 (hv1 1)
  set v2 := Function.update v1 1 (t * sgn b1)
  have hv2 := hupd v1 hv1 1 b1
  obtain ⟨b2, h2⟩ := exists_update_ge hf 2 (hv2 2)
  refine ⟨![b0, b1, b2], h0.trans (h1.trans (h2.trans (le_of_eq ?_)))⟩
  congr 1
  funext k
  fin_cases k <;> simp [v1, Function.update]

/-- `|N v|²` with `N = (n i k)`. -/
@[expose] def quadN (n : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ := ∑ i, (∑ k, n i k * v k) ^ 2

theorem convexOn_quadN (n : Fin 3 → Fin 3 → ℝ) : ConvexOn ℝ Set.univ (quadN n) := by
  have hi : ∀ i, ConvexOn ℝ Set.univ fun v : Fin 3 → ℝ => (∑ k, n i k * v k) ^ 2 := fun i => by
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ k, n i k * v k
        map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring }
    exact (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap L
  have e : quadN n = fun v => (∑ k, n 0 k * v k) ^ 2 + (∑ k, n 1 k * v k) ^ 2 +
      (∑ k, n 2 k * v k) ^ 2 := by
    funext v; simp [quadN, Fin.sum_univ_three]
  rw [e]
  exact ((hi 0).add (hi 1)).add (hi 2)

/-- `|N σ|²` for a sign vector `σ`. -/
@[expose] def sgnS (n : Fin 3 → Fin 3 → ℝ) (σ : Fin 3 → Bool) : ℝ := quadN n fun k => sgn (σ k)

/-- `max_σ |N σ|²` over the eight sign vectors. -/
@[expose] def sgnMax (n : Fin 3 → Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (sgnS n)

theorem quadN_smul (n : Fin 3 → Fin 3 → ℝ) (t : ℝ) (σ : Fin 3 → Bool) :
    quadN n (fun k => t * sgn (σ k)) = t ^ 2 * sgnS n σ := by
  simp only [sgnS, quadN, Fin.sum_univ_three]; ring

/-- **The sharp constant for every invertible `3 × 3` matrix (manuscript, Proposition 5.2).**
For `M = (m k j)` with rows `r_k` and two-sided inverse `N = (n i k)`, the least value of
`μ(u) = max_k |r_k · u|` on Euclidean unit vectors is `1 / max_{σ ∈ {±1}³} |N σ|₂`. -/
theorem isLeast_muOf_general {m n : Fin 3 → Fin 3 → ℝ} {r0 r1 r2 : Space}
    (hr0 : r0 = toLp 2 ![m 0 0, m 0 1, m 0 2]) (hr1 : r1 = toLp 2 ![m 1 0, m 1 1, m 1 2])
    (hr2 : r2 = toLp 2 ![m 2 0, m 2 1, m 2 2])
    (hNM : ∀ i j, ∑ k, n i k * m k j = if i = j then 1 else 0)
    (hMN : ∀ i j, ∑ k, m i k * n k j = if i = j then 1 else 0) :
    IsLeast {μ | ∃ u : Space, ‖u‖ = 1 ∧ μ = muOf r0 r1 r2 u} (Real.sqrt (sgnMax n))⁻¹ := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (sgnS n)
  set S := sgnMax n with hSdef
  have hSσ : S = sgnS n σ := hσ
  set c : Fin 3 → ℝ := fun i => ∑ k, n i k * sgn (σ k) with hc
  have hMc : ∀ k, ∑ j, m k j * c j = sgn (σ k) := fun k => by
    calc ∑ j, m k j * c j = ∑ j, ∑ l, m k j * n j l * sgn (σ l) := by
          simp [hc, Finset.mul_sum, mul_assoc]
      _ = ∑ l, (∑ j, m k j * n j l) * sgn (σ l) := by
          rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ = ∑ l, (if k = l then (1 : ℝ) else 0) * sgn (σ l) :=
          Finset.sum_congr rfl fun l _ => by rw [hMN k l]
      _ = sgn (σ k) := by simp
  have hScS : S = ∑ i, c i ^ 2 := by rw [hSσ]; rfl
  have hS : 0 < S := by
    have hc0 : c ≠ 0 := fun h0 => by
      have := hMc 0
      simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
      have h1 := abs_sgn (σ 0)
      rw [← this, abs_zero] at h1
      exact zero_ne_one h1
    rcases Function.ne_iff.mp hc0 with ⟨i, hi⟩
    have h1 : 0 < c i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    rw [hScS]
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun j _ => sq_nonneg (c j))
      (Finset.mem_univ i))
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hsqpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hrow : ∀ u : Space, ⟪r0, u⟫ = ∑ j, m 0 j * u j ∧ ⟪r1, u⟫ = ∑ j, m 1 j * u j ∧
      ⟪r2, u⟫ = ∑ j, m 2 j * u j := fun u => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hr0, hr1, hr2, inner_coords, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · -- attained at `u = N σ / |N σ|`
    set u0 : Space := toLp 2 ![c 0 / Real.sqrt S, c 1 / Real.sqrt S, c 2 / Real.sqrt S]
      with hu0
    have hu0i : ∀ j, u0 j = c j / Real.sqrt S := fun j => by
      fin_cases j <;> simp [hu0]
    have hv : ∀ k, |∑ j, m k j * u0 j| = (Real.sqrt S)⁻¹ := fun k => by
      simp_rw [hu0i, mul_div_assoc', ← Finset.sum_div, hMc k, abs_div, abs_sgn,
        abs_of_pos hsqpos, one_div]
    refine ⟨u0, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hu0i, div_pow, hsq, ← Finset.sum_div, ← hScS]
      rw [one_pow, div_self hS.ne']
    · obtain ⟨h0, h1, h2⟩ := hrow u0
      rw [muOf, h0, h1, h2, hv 0, hv 1, hv 2, max_self, max_self]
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
    have hu_i : ∀ i, u i = ∑ k, n i k * v k := fun i => by
      calc u i = ∑ j, (if i = j then (1 : ℝ) else 0) * u j := by simp
        _ = ∑ j, (∑ k, n i k * m k j) * u j :=
          Finset.sum_congr rfl fun j _ => by rw [hNM i j]
        _ = ∑ k, n i k * v k := by
          simp only [hvdef, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hnorm : (1 : ℝ) = quadN n v := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs, hu_i] at h1
      rw [← h1]
      rfl
    obtain ⟨τ, hτ⟩ := exists_vertex_ge (convexOn_quadN n) hvμ
    rw [quadN_smul] at hτ
    have hτS : sgnS n τ ≤ S := Finset.le_sup' (sgnS n) (Finset.mem_univ τ)
    have h1 : 1 ≤ μ ^ 2 * S := by
      rw [hnorm]
      exact hτ.trans (mul_le_mul_of_nonneg_left hτS (sq_nonneg μ))
    have h2 : 1 ≤ (μ * Real.sqrt S) ^ 2 := by rw [mul_pow, hsq]; exact h1
    have h3 : 1 ≤ μ * Real.sqrt S := by
      nlinarith [mul_nonneg hμ0 hsqpos.le]
    rw [inv_le_iff_one_le_mul₀ hsqpos]
    linarith [mul_comm μ (Real.sqrt S)]

end PlasmaLean.Fields.RankJet
