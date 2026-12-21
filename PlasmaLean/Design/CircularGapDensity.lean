/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapLarge
public import PlasmaLean.Design.CircularGapCount
public import PlasmaLean.Design.CircularGapLocal

/-! # Local density at every stronger Diophantine centre -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {a γ : ℝ} {m n : ℕ}

theorem gap_tail (hp : 0 < γ) (ha : a ∈ retained γ m) (mn : m ≤ n) (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, discarded a h (γ/2) n ⊆ ⋃ j : ℕ, gap a h (γ/2) n (j+N) := by
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range N, 0 < j →
      (j:ℝ)*h < γ/2 / (j:ℝ)^m := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases hj : 0 < j
    · have ev : ∀ᶠ h : ℝ in 𝓝 0, (j:ℝ)*h < γ/2 / (j:ℝ)^m :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (gt_mem_nhds (by simp; positivity))
      exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ e _ => e
    exact Eventually.of_forall fun _ p => (hj p).elim
  filter_upwards [small] with h hs
  rintro x ⟨hx,bad⟩
  change ¬ ∀ j : ℕ, 0 < j → ∀ k : ℤ, γ/2 / (j:ℝ)^n ≤ |(j:ℝ)*x-k| at bad
  push Not at bad
  obtain ⟨j,hj,k,hk⟩ := bad
  have mem : x ∈ gap a h (γ/2) n j := ⟨hx,k,hk⟩
  have le : N ≤ j := le_of_not_gt fun e =>
    (hs j (Finset.mem_range.mpr e) hj).asymm (gap_large hp ha mn hj ⟨x,mem⟩)
  exact mem_iUnion.mpr ⟨j-N,by rwa [Nat.sub_add_cancel le]⟩

theorem local_bound (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ m)
    (mn : m+2 ≤ n) {h : ℝ} (ph : 0 < h) (hh : h ≤ 1) {j : ℕ} (hj : 0 < j)
    (e : (gap a h (γ/2) n j).Nonempty) :
    volume (gap a h (γ/2) n j) ≤ ENNReal.ofReal (32*h * (1/(j:ℝ)^2)) := by
  by_cases wide : m+3 ≤ n
  · apply (gap_count hh (half_pos hp) (by linarith) hj).trans
    exact ENNReal.ofReal_le_ofReal ((gap_small hp ha wide hj e).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  apply (gap_local ph (half_pos hp) (by linarith) hj).trans
  apply ENNReal.ofReal_le_ofReal
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have e₁ : 16 * (γ/2) / (j:ℝ)^n ≤ 16 / (j:ℝ)^2 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ j1 (show 2 ≤ n by omega))).trans
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e₂ : 16 * (γ/2) / (j:ℝ)^n * (1/j) ≤ 16*h * (1/(j:ℝ)^2) := by
    have d := gap_large hp ha (by omega : m ≤ n) hj e
    rw [show n = m+2 by omega,pow_add]
    field_simp at d ⊢
    linarith
  rw [mul_add]
  have t₁ := mul_le_mul_of_nonneg_right e₁ ph.le
  simp only [div_eq_mul_inv] at t₁ e₂ ⊢
  linarith

theorem gap_density (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ m)
    (mn : m+2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, volume (discarded a h (γ/2) n) ≤ ENNReal.ofReal (ε*h) := by
  let w := fun j : ℕ => 1/(j:ℝ)^2
  have sm : Summable w := Real.summable_one_div_nat_pow.mpr (by norm_num)
  obtain ⟨N,hN,tail⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_sum_nat_add w).eventually (gt_mem_nhds (show 0 < ε/32 by positivity)))).exists
  filter_upwards [gap_tail hp ha (by omega : m ≤ n) N,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with h cover ph hh
  change 0 < h at ph
  have bound (j : ℕ) : volume (gap a h (γ/2) n (j+N)) ≤
      ENNReal.ofReal (32*h*w (j+N)) := by
    rcases (gap a h (γ/2) n (j+N)).eq_empty_or_nonempty with e|e
    · simp [e]
    have hj : 0 < j+N := by omega
    exact local_bound hp hg ha mn ph hh.le hj e
  apply (measure_mono cover).trans
  apply (measure_iUnion_le _).trans
  apply (tsum_le_tsum (f := fun j => volume (gap a h (γ/2) n (j+N)))
    (g := fun j => ENNReal.ofReal (32*h*w (j+N))) bound).trans
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold w; positivity)
    (((summable_nat_add_iff N).mpr sm).mul_left _), tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  change (∑' k, w (k+N)) < ε/32 at tail
  nlinarith

end PlasmaLean.Circular.CoilControl
