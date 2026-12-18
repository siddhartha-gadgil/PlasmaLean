/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSBallEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A uniform quadratic lower bound on small balls (manuscript, Proposition 5.3)

`QSRank.ball_estimate` gives `1 − L r ≤ C_r δ` with a constant depending on the radius, and loses
control as `r ↓ 0`. This module makes the estimate uniform in the radius (handoff brief, p. 6).

* `BallData.weighted_estimate`: the last part of `ball_estimate` for any bump `χ ≥ 0` of mass one
  supported in `K ⊆ B̄_ρ(x₀)` with `ballWeight ≤ M₀` on `K`: `1 − L ρ ≤ M₀ vol(K) δ`.
* `chiR x₀ ρ`: the rescaled bump `ρ⁻³ χ₀((x − x₀)/ρ)` of a fixed bump `χ₀`; mass one, supported in
  `B̄_{ρ/4}(x₀)`, with `‖D^j χ_ρ‖ ≤ ρ^{-3-j} C_χ` (`norm_iteratedFDeriv_chiR_le`).
* `weight_le`: on a compact `K'` inside an open set where `B` is smooth and `R(B) ≠ 0`, the weight
  is at most `W (|χ| + ‖Dχ‖ + ‖D²χ‖)` with `W` independent of `χ`: at most two derivatives hit the
  bump.
* `uniform_ball_estimate` (**Proposition 5.3, lower bound**): if `B` is smooth near `x₀`, with
  `B(x₀) ≠ 0` and `R(B)(x₀) ≠ 0`, there are `c, r₀ > 0` such that for every `0 < r ≤ r₀`, every
  `C¹` pair `(ξ, ψ)` on `B_r(x₀)` with `|ξ(x₀)| = 1` and `ξ` `L`-Lipschitz, every common bound `δ`
  on the three errors over `B_r(x₀)`, and every `0 < ρ ≤ r` with `L ρ ≤ 1/2`, `δ ≥ c ρ²`. Taking
  `ρ = r` for `L = 0` and `ρ = min(r, 1/(2L))` otherwise gives the manuscript's statement
  (`uniform_ball_estimate_min`).
-/

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Metric Topology Filter
open scoped ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## The weighted estimate -/

namespace BallData

variable {B : Space → Space} {χ : Space → ℝ} {U K : Set Space}

/-- **The weighted estimate.** For a bump `χ ≥ 0` of mass one vanishing off `K ⊆ B̄_ρ(x₀)` and a
bound `M₀` for `ballWeight` on `K`: `1 − L ρ ≤ M₀ vol(K) δ`. -/
theorem weighted_estimate (D : BallData B χ U K) {x₀ : Space} (hx₀ : x₀ ∈ U) {ρ M₀ : ℝ}
    (hKρ : K ⊆ closedBall x₀ ρ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∫ y, χ y = 1)
    (hM : ∀ y ∈ K, ballWeight B χ y ≤ M₀) (hB0 : ∀ y ∈ U, B y ≠ 0)
    {ξ : Space → Space} {ψ : Space → ℝ} {L : NNReal} {δ : ℝ}
    (hξ : ContDiffOn ℝ 1 ξ U) (hψ : ContDiffOn ℝ 1 ψ U) (hξ0 : ‖ξ x₀‖ = 1)
    (hL : LipschitzOnWith L ξ U) (hd : ∀ x ∈ U, |fieldDiv ξ x| ≤ δ)
    (hE : ∀ x ∈ U, ‖errE B ξ ψ x‖ ≤ δ)
    (hh : ∀ x ∈ U, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) :
    1 - L * ρ ≤ M₀ * volume.real K * δ := by
  set v := ξ x₀
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd x₀ hx₀)
  have hξd : ∀ y ∈ U, DifferentiableAt ℝ ξ y := fun y hy =>
    (hξ.contDiffAt (D.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  have hψd : ∀ y ∈ U, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (D.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨hDi, hD0, hDv⟩ := D.ballDiv_props v hξ hψ
  have hχi : Integrable χ :=
    D.bump.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish D.isCompact D.bump_vanish)
  have hint1 : Integrable (fun y => χ y * ⟪v, ξ y⟫) := by
    have hv : ∀ y ∉ K, χ y * ⟪v, ξ y⟫ = 0 := fun y hy => by simp [D.bump_vanish y hy]
    exact (continuous_of_vanish D.isOpen D.isCompact.isClosed D.subset
      (D.bump.continuous.continuousOn.mul (continuousOn_const.inner hξ.continuousOn)) hv
      ).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish D.isCompact hv)
  have hlow : ∀ y ∈ K, 1 - L * ρ ≤ ⟪v, ξ y⟫ := by
    intro y hy
    have hdist : dist (ξ y) v ≤ L * dist y x₀ := hL.dist_le_mul y (D.subset hy) x₀ hx₀
    have hyr : dist y x₀ ≤ ρ := mem_closedBall.mp (hKρ hy)
    have h1 : ⟪v, ξ y⟫ = ⟪v, v⟫ + ⟪v, ξ y - v⟫ := by rw [inner_sub_right]; ring
    have h2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ0]; norm_num
    have h3 := (abs_le.mp (abs_real_inner_le_norm v (ξ y - v))).1
    rw [hξ0, one_mul, ← dist_eq_norm] at h3
    have h4 : (L : ℝ) * dist y x₀ ≤ L * ρ := mul_le_mul_of_nonneg_left hyr L.2
    linarith
  have hχint : ∫ y, χ y * (1 - L * ρ) = 1 - L * ρ := by
    rw [integral_mul_const, hχ1, one_mul]
  have hge : 1 - L * ρ ≤ ∫ y, χ y * ⟪v, ξ y⟫ := by
    rw [← hχint]
    refine integral_mono (hχi.mul_const _) hint1 fun y => ?_
    by_cases hy : y ∈ K
    · exact mul_le_mul_of_nonneg_left (hlow y hy) (hχ0 y)
    · simp [D.bump_vanish y hy]
  have hpt : ∀ y, ‖χ y * ⟪v, ξ y⟫ - ballDiv B χ ξ ψ v y‖ ≤ K.indicator (fun _ => δ * M₀) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
        D.identity v (D.subset hy) (hξd y (D.subset hy)) (hψd y (D.subset hy))]
      exact (D.rhs_bound hξ0 (D.subset hy) (hB0 y (D.subset hy)) (hd y (D.subset hy))
        (hE y (D.subset hy)) (hh y (D.subset hy))).trans
        (mul_le_mul_of_nonneg_left (hM y hy) hδ)
    · simp [Set.indicator_of_notMem hy, D.bump_vanish y hy, hDv y hy]
  have hind : Integrable (K.indicator fun _ => δ * M₀) :=
    (integrableOn_const D.isCompact.measure_lt_top.ne).integrable_indicator
      D.isCompact.isClosed.measurableSet
  have hbound := norm_integral_le_of_norm_le hind (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ D.isCompact.isClosed.measurableSet, smul_eq_mul] at hbound
  rw [integral_sub hint1 hDi, hD0, sub_zero, Real.norm_eq_abs] at hbound
  calc 1 - L * ρ ≤ ∫ y, χ y * ⟪v, ξ y⟫ := hge
    _ ≤ |∫ y, χ y * ⟪v, ξ y⟫| := le_abs_self _
    _ ≤ volume.real K * (δ * M₀) := hbound
    _ = M₀ * volume.real K * δ := by ring

end BallData

/-! ## The rescaled bump -/

/-- A fixed bump at the origin, with radii `1/8` and `1/4`. -/
def bump0 : ContDiffBump (0 : Space) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The fixed normalised bump `χ₀ ≥ 0`, of mass one, supported in `B̄_{1/4}(0)`. -/
def chi0 : Space → ℝ := bump0.normed volume

theorem chi0_contDiff : ContDiff ℝ ∞ chi0 := bump0.contDiff_normed

theorem chi0_vanish {z : Space} (hz : 1 / 4 < ‖z‖) : chi0 z = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  rw [chi0, bump0.tsupport_normed_eq, mem_closedBall, dist_zero_right]
  change ¬ ‖z‖ ≤ 1 / 4
  linarith

theorem chi0_hasCompactSupport : HasCompactSupport chi0 := bump0.hasCompactSupport_normed

/-- A bound for the first three derivatives of `χ₀`. -/
theorem exists_chi0_bound : ∃ C, 1 ≤ C ∧ ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j chi0 z‖ ≤ C := by
  have hb : ∀ j : ℕ, ∃ C, ∀ z, ‖iteratedFDeriv ℝ j chi0 z‖ ≤ C := fun j =>
    (chi0_contDiff.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (chi0_hasCompactSupport.iteratedFDeriv j)
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  refine ⟨1 + |C0| + |C1| + |C2|, by linarith [abs_nonneg C0, abs_nonneg C1, abs_nonneg C2],
    fun j hj z => ?_⟩
  interval_cases j
  · linarith [h0 z, le_abs_self C0, abs_nonneg C1, abs_nonneg C2]
  · linarith [h1 z, le_abs_self C1, abs_nonneg C0, abs_nonneg C2]
  · linarith [h2 z, le_abs_self C2, abs_nonneg C0, abs_nonneg C1]

/-- The rescaled bump `χ_ρ(y) = ρ⁻³ χ₀((y − x₀)/ρ)`. -/
def chiR (x₀ : Space) (ρ : ℝ) (y : Space) : ℝ := (ρ ^ 3)⁻¹ * chi0 (ρ⁻¹ • (y - x₀))

theorem chiR_contDiff (x₀ : Space) (ρ : ℝ) : ContDiff ℝ ∞ (chiR x₀ ρ) :=
  contDiff_const.mul (chi0_contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹))

theorem chiR_nonneg (x₀ : Space) {ρ : ℝ} (hρ : 0 < ρ) (y : Space) : 0 ≤ chiR x₀ ρ y :=
  mul_nonneg (by positivity) (bump0.nonneg_normed _)

theorem chiR_vanish (x₀ : Space) {ρ : ℝ} (hρ : 0 < ρ) {y : Space}
    (hy : y ∉ closedBall x₀ (ρ / 4)) : chiR x₀ ρ y = 0 := by
  rw [mem_closedBall, not_le, dist_eq_norm] at hy
  have h : 1 / 4 < ‖ρ⁻¹ • (y - x₀)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    rw [lt_inv_mul_iff₀ hρ]
    linarith
  simp [chiR, chi0_vanish h]

theorem integral_chiR (x₀ : Space) {ρ : ℝ} (hρ : 0 < ρ) : ∫ y, chiR x₀ ρ y = 1 := by
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  unfold chiR
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => chi0 (ρ⁻¹ • y)) x₀,
    Measure.integral_comp_inv_smul_of_nonneg volume chi0 hρ.le, h3, smul_eq_mul, chi0,
    bump0.integral_normed, mul_one, inv_mul_cancel₀ (by positivity)]

/-- **Derivatives of the rescaled bump**: `‖D^j χ_ρ‖ ≤ ρ⁻³ ρ^{-j} C` with `C` bounding the
derivatives of `χ₀`. -/
theorem norm_iteratedFDeriv_chiR_le (x₀ : Space) {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ}
    (hC : ∀ z, ‖iteratedFDeriv ℝ j chi0 z‖ ≤ C) (y : Space) :
    ‖iteratedFDeriv ℝ j (chiR x₀ ρ) y‖ ≤ (ρ ^ 3)⁻¹ * (ρ⁻¹ ^ j * C) := by
  set Lρ : Space →L[ℝ] Space := ρ⁻¹ • ContinuousLinearMap.id ℝ Space
  have hL : ‖Lρ‖ ≤ ρ⁻¹ := by
    refine (norm_smul_le (ρ⁻¹ : ℝ) (ContinuousLinearMap.id ℝ Space)).trans ?_
    rw [norm_inv, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have e : chiR x₀ ρ = (ρ ^ 3)⁻¹ • fun y => (chi0 ∘ Lρ) (y - x₀) := by
    funext y; simp [chiR, Lρ]
  have hg : ContDiff ℝ ∞ (chi0 ∘ Lρ) := chi0_contDiff.comp Lρ.contDiff
  have hc : ContDiffAt ℝ j (fun y => (chi0 ∘ Lρ) (y - x₀)) y :=
    ((hg.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [e, iteratedFDeriv_const_smul_apply (a := (ρ ^ 3)⁻¹) hc,
    norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hρ.le,
    iteratedFDeriv_comp_sub, Lρ.iteratedFDeriv_comp_right chi0_contDiff _
      (by exact_mod_cast le_top)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL j) (hC _) (norm_nonneg _)
    (by positivity)

/-! ## The weight is controlled by two derivatives of the bump -/

/-- `|χ| + ‖Dχ‖ + ‖D²χ‖` at a point. -/
def chiNorm (χ : Space → ℝ) (y : Space) : ℝ :=
  ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j χ y‖

theorem chiNorm_nonneg (χ : Space → ℝ) (y : Space) : 0 ≤ chiNorm χ y :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Bounds for the first three derivatives of a function smooth on an open set, uniformly on a
compact subset. -/
theorem exists_iter_bound {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : Space → E'} {U K : Set Space} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g y‖ ≤ C := by
  have hb : ∀ k : ℕ, ∃ C, ∀ y ∈ K, ‖iteratedFDeriv ℝ k g y‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).mono hKU)
    exact ⟨C, fun y hy => by rw [← iteratedFDerivWithin_of_isOpen k hU (hKU hy)]; exact hC y hy⟩
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  refine ⟨|C0| + |C1| + |C2|, by positivity, fun y hy k hk => ?_⟩
  interval_cases k
  · linarith [h0 y hy, le_abs_self C0, abs_nonneg C1, abs_nonneg C2]
  · linarith [h1 y hy, le_abs_self C1, abs_nonneg C0, abs_nonneg C2]
  · linarith [h2 y hy, le_abs_self C2, abs_nonneg C0, abs_nonneg C1]

/-- **Leibniz bound.** For `k ≤ 2`, `‖D^k (χ s)‖ ≤ 4 Λ (|χ| + ‖Dχ‖ + ‖D²χ‖)` where `Λ` bounds the
first three derivatives of `s` at the point. -/
theorem norm_iter_smul_le {U : Set Space} (hU : IsOpen U) {χ : Space → ℝ} {s : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hs : ContDiffOn ℝ ∞ s U) {y : Space} (hy : y ∈ U) {Λ : ℝ}
    (hΛ : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k s y‖ ≤ Λ) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => χ z • s z) y‖ ≤ 4 * Λ * chiNorm χ y := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0 (by norm_num))
  have h := norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hs hU.uniqueDiffOn hy (n := k)
    (by exact_mod_cast le_top)
  have e1 : ∀ i, iteratedFDerivWithin ℝ i χ U y = iteratedFDeriv ℝ i χ y := fun i =>
    iteratedFDerivWithin_of_isOpen i hU hy
  have e2 : ∀ i, iteratedFDerivWithin ℝ i s U y = iteratedFDeriv ℝ i s y := fun i =>
    iteratedFDerivWithin_of_isOpen i hU hy
  simp only [e1, e2, iteratedFDerivWithin_of_isOpen k hU hy] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ y‖ *
          ‖iteratedFDeriv ℝ (k - i) s y‖
      ≤ ∑ i ∈ Finset.range (k + 1), 4 * Λ * ‖iteratedFDeriv ℝ i χ y‖ :=
        Finset.sum_le_sum fun i _ => by
          have hc : (k.choose i : ℝ) ≤ 4 := by
            have h1 := Nat.choose_le_two_pow k i
            have h2 : 2 ^ k ≤ 4 := by interval_cases k <;> norm_num
            exact_mod_cast h1.trans h2
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ y‖ * ‖iteratedFDeriv ℝ (k - i) s y‖
              ≤ 4 * ‖iteratedFDeriv ℝ i χ y‖ * Λ := by
                gcongr
                exact hΛ _ (by omega)
            _ = 4 * Λ * ‖iteratedFDeriv ℝ i χ y‖ := by ring
    _ = 4 * Λ * ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i χ y‖ := by
        rw [Finset.mul_sum]
    _ ≤ 4 * Λ * chiNorm χ y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by omega)) fun _ _ _ => norm_nonneg _) (by positivity)

/-- **The weight is controlled by two derivatives of the bump.** On a compact `K` inside an open
`U` where `B` is smooth with `R(B) ≠ 0`, there is `W` such that for every smooth `χ`,
`ballWeight B χ ≤ W (|χ| + ‖Dχ‖ + ‖D²χ‖)` on `K`. -/
theorem weight_le {B : Space → Space} {U K : Set Space} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hB : ContDiffOn ℝ ∞ B U) (hR : ∀ y ∈ U, rankForm B y ≠ 0) :
    ∃ W, 0 ≤ W ∧ ∀ χ : Space → ℝ, ContDiff ℝ ∞ χ → ∀ y ∈ K,
      ballWeight B χ y ≤ W * chiNorm χ y := by
  have D0 : BallData B (fun _ => (0 : ℝ)) U K :=
    ⟨hU, hK, hKU, hB, hR, contDiff_zero_fun, fun _ _ => rfl⟩
  have hq := D0.qB_smooth
  have hp := D0.pB_smooth
  have hw := D0.wB_smooth
  have hRi := D0.rankForm_smooth.inv hR
  have gq := contDiffOn_gradient_infty hU hq
  have gp := contDiffOn_gradient_infty hU hp
  have gw := contDiffOn_gradient_infty hU hw
  set s0 : Space → Space := fun y => (rankForm B y)⁻¹ • cross (gradient (pB B) y)
    (gradient (wB B) y)
  set s1 : Space → Space := fun y => (rankForm B y)⁻¹ • cross (gradient (wB B) y)
    (gradient (qB B) y)
  set s2 : Space → Space := fun y => (rankForm B y)⁻¹ • cross (gradient (qB B) y)
    (gradient (pB B) y)
  have hs0 : ContDiffOn ℝ ∞ s0 U := hRi.smul (contDiffOn_cross gp gw)
  have hs1 : ContDiffOn ℝ ∞ s1 U := hRi.smul (contDiffOn_cross gw gq)
  have hs2 : ContDiffOn ℝ ∞ s2 U := hRi.smul (contDiffOn_cross gq gp)
  obtain ⟨C0, C0n, hC0⟩ := exists_iter_bound hU hK hKU hs0
  obtain ⟨C1, C1n, hC1⟩ := exists_iter_bound hU hK hKU hs1
  obtain ⟨C2, C2n, hC2⟩ := exists_iter_bound hU hK hKU hs2
  obtain ⟨CB, CBn, hCB⟩ := exists_iter_bound hU hK hKU hB
  obtain ⟨Cw, Cwn, hCw⟩ := exists_iter_bound hU hK hKU hw
  obtain ⟨Cp, Cpn, hCp⟩ := exists_iter_bound hU hK hKU hp
  obtain ⟨Cgp, Cgpn, hCgp⟩ := exists_iter_bound hU hK hKU gp
  obtain ⟨Cgq, Cgqn, hCgq⟩ := exists_iter_bound hU hK hKU gq
  set Λ := 1 + C0 + C1 + C2 + CB + Cw + Cp + Cgp + Cgq with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  refine ⟨60 * Λ ^ 4, by positivity, fun χ hχ y hy => ?_⟩
  have hyU := hKU hy
  have bd : ∀ {C : ℝ} {E' : Type _} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : Space → E'},
      C ≤ Λ → (∀ k ≤ 2, ‖iteratedFDeriv ℝ k g y‖ ≤ C) → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k g y‖ ≤ Λ := fun hCΛ h k hk => (h k hk).trans hCΛ
  have b0 := bd (by linarith) (hC0 y hy)
  have b1 := bd (by linarith) (hC1 y hy)
  have b2 := bd (by linarith) (hC2 y hy)
  have bB := bd (by linarith) (hCB y hy)
  have bw := bd (by linarith) (hCw y hy)
  have bp := bd (by linarith) (hCp y hy)
  have bgp := bd (by linarith) (hCgp y hy)
  have bgq := bd (by linarith) (hCgq y hy)
  clear_value Λ
  set X := chiNorm χ y
  have hX : 0 ≤ X := chiNorm_nonneg χ y
  have eA0 : coefA0 B χ = fun z => χ z • s0 z := by
    funext z; simp only [coefA0, coefScale, s0, smul_smul]
  have eA1 : coefA1 B χ = fun z => χ z • s1 z := by
    funext z; simp only [coefA1, coefScale, s1, smul_smul]
  have eA2 : coefA2 B χ = fun z => χ z • s2 z := by
    funext z; simp only [coefA2, coefScale, s2, smul_smul]
  have L0 := fun k hk => norm_iter_smul_le hU hχ hs0 hyU b0 (k := k) hk
  have L1 := fun k hk => norm_iter_smul_le hU hχ hs1 hyU b1 (k := k) hk
  have L2 := fun k hk => norm_iter_smul_le hU hχ hs2 hyU b2 (k := k) hk
  rw [← eA0] at L0
  rw [← eA1] at L1
  rw [← eA2] at L2
  -- values and first two derivatives
  have nA0 : ‖coefA0 B χ y‖ ≤ 4 * Λ * X := by
    simpa [norm_iteratedFDeriv_zero] using L0 0 (by norm_num)
  have nA1 : ‖coefA1 B χ y‖ ≤ 4 * Λ * X := by
    simpa [norm_iteratedFDeriv_zero] using L1 0 (by norm_num)
  have nA2 : ‖coefA2 B χ y‖ ≤ 4 * Λ * X := by
    simpa [norm_iteratedFDeriv_zero] using L2 0 (by norm_num)
  have dA1 : ‖fderiv ℝ (coefA1 B χ) y‖ ≤ 4 * Λ * X := by
    rw [← norm_iteratedFDeriv_one]; exact L1 1 (by norm_num)
  have dA2 : ‖fderiv ℝ (coefA2 B χ) y‖ ≤ 4 * Λ * X := by
    rw [← norm_iteratedFDeriv_one]; exact L2 1 (by norm_num)
  have ddA2 : ‖fderiv ℝ (fderiv ℝ (coefA2 B χ)) y‖ ≤ 4 * Λ * X := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact L2 2 (by norm_num)
  have nB : ‖B y‖ ≤ Λ := by simpa [norm_iteratedFDeriv_zero] using bB 0 (by norm_num)
  have dB : ‖fderiv ℝ B y‖ ≤ Λ := by rw [← norm_iteratedFDeriv_one]; exact bB 1 (by norm_num)
  have nw : |wB B y| ≤ Λ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using bw 0 (by norm_num)
  have np : |pB B y| ≤ Λ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using bp 0 (by norm_num)
  have ngp : ‖gradient (pB B) y‖ ≤ Λ := by
    simpa [norm_iteratedFDeriv_zero] using bgp 0 (by norm_num)
  have ngq : ‖gradient (qB B) y‖ ≤ Λ := by
    simpa [norm_iteratedFDeriv_zero] using bgq 0 (by norm_num)
  -- smoothness at `y`
  have hUy := hU.mem_nhds hyU
  have cA1 : ContDiffAt ℝ ∞ (coefA1 B χ) y := by
    rw [eA1]; exact (hχ.contDiffOn.smul hs1).contDiffAt hUy
  have cA2 : ContDiffAt ℝ ∞ (coefA2 B χ) y := by
    rw [eA2]; exact (hχ.contDiffOn.smul hs2).contDiffAt hUy
  have hBd : DifferentiableAt ℝ B y := (hB.contDiffAt hUy).differentiableAt (by simp)
  have hdA2d : DifferentiableAt ℝ (fderiv ℝ (coefA2 B χ)) y :=
    (cA2.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  -- `Bv = A₁ − DA₂ · B` and its derivative
  have nBv : ‖coefBv B χ y‖ ≤ 4 * Λ * X + 4 * Λ * X * Λ := by
    rw [coefBv]
    refine (norm_sub_le _ _).trans (add_le_add nA1 ?_)
    exact ((fderiv ℝ (coefA2 B χ) y).le_opNorm _).trans
      (mul_le_mul dA2 nB (norm_nonneg _) (by positivity))
  have eBv : coefBv B χ = fun z => coefA1 B χ z - fderiv ℝ (coefA2 B χ) z (B z) := rfl
  have dBv : ‖fderiv ℝ (coefBv B χ) y‖ ≤ 4 * Λ * X + (4 * Λ * X * Λ + 4 * Λ * X * Λ) := by
    rw [eBv, fderiv_fun_sub (cA1.differentiableAt (by simp)) (hdA2d.clm_apply hBd),
      fderiv_clm_apply hdA2d hBd]
    refine (norm_sub_le _ _).trans (add_le_add dA1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul dA2 dB (norm_nonneg _) (by positivity))
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul ddA2 nB (norm_nonneg _) (by positivity)
  have nF : ‖coefF B χ y‖ ≤
      4 * Λ * X + (4 * Λ * X + (4 * Λ * X * Λ + 4 * Λ * X * Λ)) * Λ := by
    rw [coefF]
    refine (norm_sub_le _ _).trans (add_le_add nA0 ?_)
    exact ((fderiv ℝ (coefBv B χ) y).le_opNorm _).trans
      (mul_le_mul dBv nB (norm_nonneg _) (by positivity))
  -- the weight
  have hT : 0 ≤ Λ * X := by positivity
  have t1 : 2 * ‖B y‖ * ‖coefF B χ y‖ ≤
      2 * Λ * (4 * Λ * X + (4 * Λ * X + (4 * Λ * X * Λ + 4 * Λ * X * Λ)) * Λ) := by
    have := mul_le_mul nB nF (norm_nonneg _) (by positivity)
    linear_combination 2 * this
  have t2 : ‖coefA2 B χ y‖ * |wB B y| ≤ 4 * Λ * X * Λ :=
    mul_le_mul nA2 nw (abs_nonneg _) (by positivity)
  have t3 : ‖coefBv B χ y‖ * |pB B y| ≤ (4 * Λ * X + 4 * Λ * X * Λ) * Λ :=
    mul_le_mul nBv np (abs_nonneg _) (by positivity)
  have t4 : ‖fderiv ℝ (coefA2 B χ) y‖ * ‖gradient (pB B) y‖ ≤ 4 * Λ * X * Λ :=
    mul_le_mul dA2 ngp (norm_nonneg _) (by positivity)
  have t5 : ‖fderiv ℝ (coefBv B χ) y‖ * ‖gradient (qB B) y‖ ≤
      (4 * Λ * X + (4 * Λ * X * Λ + 4 * Λ * X * Λ)) * Λ :=
    mul_le_mul dBv ngq (norm_nonneg _) (by positivity)
  have p2 : Λ * (Λ * X) ≤ Λ ^ 3 * (Λ * X) := by
    have : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this hT
  have p3 : Λ ^ 2 * (Λ * X) ≤ Λ ^ 3 * (Λ * X) := by
    have : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this hT
  unfold ballWeight
  have e60 : 60 * Λ ^ 4 * X = 60 * (Λ ^ 3 * (Λ * X)) := by ring
  rw [e60]
  linear_combination t1 + t2 + t3 + t4 + t5 + 24 * p2 + 20 * p3

/-! ## The uniform estimate -/

theorem rankForm_contDiffOn {B : Space → Space} {U : Set Space} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) : ContDiffOn ℝ ∞ (rankForm B) U := by
  have hq := contDiffOn_qB_infty hB
  have hp := contDiffOn_along_infty hU hq hB
  have hw := contDiffOn_along_infty hU hp hB
  exact (contDiffOn_gradient_infty hU hq).inner ℝ
    (contDiffOn_cross (contDiffOn_gradient_infty hU hp) (contDiffOn_gradient_infty hU hw))

theorem volume_real_closedBall (x : Space) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall x s) = s ^ 3 * volume.real (ball (0 : Space) 1) := by
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [measureReal_def, Measure.addHaar_closedBall volume x hs, h3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **Proposition 5.3, lower bound, uniform in the radius.** Let `B` be smooth near `x₀` with
`B(x₀) ≠ 0` and `R(B)(x₀) ≠ 0`. There are `c, r₀ > 0` such that for every `0 < r ≤ r₀`, every
`C¹` pair `(ξ, ψ)` on `B_r(x₀)` with `|ξ(x₀)| = 1` and `ξ` `L`-Lipschitz there, every common
bound `δ` on `|∇ · ξ|`, `|B × ξ + ∇ψ|` and `|ξ · ∇|B||` over `B_r(x₀)`, and every `0 < ρ ≤ r`
with `L ρ ≤ 1/2`: `c ρ² ≤ δ`. The constants depend only on `B` near `x₀`. -/
theorem uniform_ball_estimate {B : Space → Space} {x₀ : Space} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB : ContDiffOn ℝ ∞ B (ball x₀ R₀)) (hB0 : B x₀ ≠ 0) (hR0 : rankForm B x₀ ≠ 0) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∀ (ξ : Space → Space) (ψ : Space → ℝ) (L : NNReal) (δ : ℝ),
      ContDiffOn ℝ 1 ξ (ball x₀ r) → ContDiffOn ℝ 1 ψ (ball x₀ r) → ‖ξ x₀‖ = 1 →
      LipschitzOnWith L ξ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, |fieldDiv ξ x| ≤ δ) →
      (∀ x ∈ ball x₀ r, ‖errE B ξ ψ x‖ ≤ δ) →
      (∀ x ∈ ball x₀ r, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) →
      ∀ ρ, 0 < ρ → ρ ≤ r → L * ρ ≤ 1 / 2 → c * ρ ^ 2 ≤ δ := by
  have hnhds : ball x₀ R₀ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hR₀
  have hBc : ContinuousAt B x₀ := hB.continuousOn.continuousAt hnhds
  have hRc : ContinuousAt (rankForm B) x₀ :=
    (rankForm_contDiffOn isOpen_ball hB).continuousOn.continuousAt hnhds
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hBc.eventually_ne hB0).and (hRc.eventually_ne hR0))
  set r₁ := min ε R₀
  have hr₁ : 0 < r₁ := lt_min hε hR₀
  have hU₁ : ∀ y ∈ ball x₀ r₁, B y ≠ 0 ∧ rankForm B y ≠ 0 := fun y hy =>
    hεb y (ball_subset_ball (min_le_left _ _) hy)
  have hBU₁ : ContDiffOn ℝ ∞ B (ball x₀ r₁) := hB.mono (ball_subset_ball (min_le_right _ _))
  set r₀ := min (r₁ / 2) 1
  have hr₀ : 0 < r₀ := lt_min (by positivity) one_pos
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  have hK'U : closedBall x₀ r₀ ⊆ ball x₀ r₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨W, hW, hWb⟩ := weight_le isOpen_ball (isCompact_closedBall x₀ r₀) hK'U hBU₁
    fun y hy => (hU₁ y hy).2
  obtain ⟨Cχ, hCχ, hCχb⟩ := exists_chi0_bound
  set V₁ := volume.real (ball (0 : Space) 1)
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set A := (W + 1) * (3 * Cχ) * V₁ / 64
  have hA : 0 < A := by positivity
  refine ⟨1 / (2 * A), r₀, by positivity, hr₀, ?_⟩
  intro r hr hrr₀ ξ ψ L δ hξ hψ hξ0 hL hd hE hh ρ hρ hρr hLρ
  have hρ1 : ρ ≤ 1 := hρr.trans (hrr₀.trans hr₀1)
  set χ := chiR x₀ ρ
  set Kρ := closedBall x₀ (ρ / 4)
  have hrU : ball x₀ r ⊆ ball x₀ r₁ :=
    ball_subset_ball (hrr₀.trans ((min_le_left _ _).trans (by linarith)))
  have hKρ : Kρ ⊆ ball x₀ r := closedBall_subset_ball (by linarith)
  have D : BallData B χ (ball x₀ r) Kρ :=
    ⟨isOpen_ball, isCompact_closedBall _ _, hKρ, hBU₁.mono hrU, fun y hy => (hU₁ y (hrU hy)).2,
      chiR_contDiff x₀ ρ, fun y hy => chiR_vanish x₀ hρ hy⟩
  -- the weight on `K_ρ`
  have hpow : ∀ j ≤ 2, (ρ ^ 3)⁻¹ * (ρ⁻¹ ^ j * Cχ) ≤ (ρ ^ 5)⁻¹ * Cχ := fun j hj => by
    rw [← mul_assoc, inv_pow, ← mul_inv, ← pow_add]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by linarith)
    exact pow_le_pow_of_le_one hρ.le hρ1 (by omega)
  have hX : ∀ y, chiNorm χ y ≤ 3 * Cχ * (ρ ^ 5)⁻¹ := fun y => by
    have b := fun j (hj : j ≤ 2) =>
      (norm_iteratedFDeriv_chiR_le x₀ hρ (hCχb j hj) y).trans (hpow j hj)
    simp only [chiNorm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith [b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num)]
  have hM : ∀ y ∈ Kρ, ballWeight B χ y ≤ (W + 1) * (3 * Cχ * (ρ ^ 5)⁻¹) := fun y hy => by
    have hyK' : y ∈ closedBall x₀ r₀ :=
      closedBall_subset_closedBall (by linarith) hy
    refine (hWb χ (chiR_contDiff x₀ ρ) y hyK').trans ?_
    have h0 := chiNorm_nonneg χ y
    calc W * chiNorm χ y ≤ (W + 1) * chiNorm χ y := by nlinarith
      _ ≤ (W + 1) * (3 * Cχ * (ρ ^ 5)⁻¹) := mul_le_mul_of_nonneg_left (hX y) (by linarith)
  have key := D.weighted_estimate (ρ := ρ) (mem_ball_self hr)
    (closedBall_subset_closedBall (by linarith : ρ / 4 ≤ ρ))
    (chiR_nonneg x₀ hρ) (integral_chiR x₀ hρ) hM (fun y hy => (hU₁ y (hrU hy)).1)
    hξ hψ hξ0 hL hd hE hh
  rw [volume_real_closedBall x₀ (by linarith)] at key
  have e : (W + 1) * (3 * Cχ * (ρ ^ 5)⁻¹) * ((ρ / 4) ^ 3 * V₁) * δ = A * δ / ρ ^ 2 := by
    simp only [A]
    field_simp
    ring
  rw [e] at key
  have h1 : 1 / 2 ≤ A * δ / ρ ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- **Proposition 5.3 as printed.** With `ρ = r` for `L = 0` and `ρ = min(r, 1/(2L))` otherwise,
`δ ≥ c ρ²`. -/
theorem uniform_ball_estimate_min {B : Space → Space} {x₀ : Space} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB : ContDiffOn ℝ ∞ B (ball x₀ R₀)) (hB0 : B x₀ ≠ 0) (hR0 : rankForm B x₀ ≠ 0) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∀ (ξ : Space → Space) (ψ : Space → ℝ) (L : NNReal) (δ : ℝ),
      ContDiffOn ℝ 1 ξ (ball x₀ r) → ContDiffOn ℝ 1 ψ (ball x₀ r) → ‖ξ x₀‖ = 1 →
      LipschitzOnWith L ξ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, |fieldDiv ξ x| ≤ δ) →
      (∀ x ∈ ball x₀ r, ‖errE B ξ ψ x‖ ≤ δ) →
      (∀ x ∈ ball x₀ r, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) →
      c * (if L = 0 then r else min r (1 / (2 * L))) ^ 2 ≤ δ := by
  obtain ⟨c, r₀, hc, hr₀, h⟩ := uniform_ball_estimate hR₀ hB hB0 hR0
  refine ⟨c, r₀, hc, hr₀, fun r hr hrr₀ ξ ψ L δ hξ hψ hξ0 hL hd hE hh => ?_⟩
  split_ifs with hL0
  · exact h r hr hrr₀ ξ ψ L δ hξ hψ hξ0 hL hd hE hh r hr le_rfl (by simp [hL0])
  · have hLp : (0 : ℝ) < L := lt_of_le_of_ne L.2 (Ne.symm (by exact_mod_cast hL0))
    refine h r hr hrr₀ ξ ψ L δ hξ hψ hξ0 hL hd hE hh _ (lt_min hr (by positivity))
      (min_le_left _ _) ?_
    calc (L : ℝ) * min r (1 / (2 * L)) ≤ L * (1 / (2 * L)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) L.2
      _ = 1 / 2 := by field_simp

/-- **Proposition 5.3 for vacuum fields.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.uniform_ball_estimate {Ω : Set Space}
    {B : Space → Space} (hB : VacuumField Ω B) {x₀ : Space} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hU : ball x₀ R₀ ⊆ Ω) (hB0 : B x₀ ≠ 0) (hR0 : rankForm B x₀ ≠ 0) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∀ (ξ : Space → Space) (ψ : Space → ℝ) (L : NNReal) (δ : ℝ),
      ContDiffOn ℝ 1 ξ (ball x₀ r) → ContDiffOn ℝ 1 ψ (ball x₀ r) → ‖ξ x₀‖ = 1 →
      LipschitzOnWith L ξ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, |fieldDiv ξ x| ≤ δ) →
      (∀ x ∈ ball x₀ r, ‖errE B ξ ψ x‖ ≤ δ) →
      (∀ x ∈ ball x₀ r, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) →
      c * (if L = 0 then r else min r (1 / (2 * L))) ^ 2 ≤ δ :=
  uniform_ball_estimate_min hR₀
    ((hB.analyticOnNhd.mono hU).contDiffOn isOpen_ball.uniqueDiffOn) hB0 hR0

end PlasmaLean.Fields.QSRank
