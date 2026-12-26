/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyWeights
public import PlasmaLean.Design.CircularMovingFrequencySum

/-! # Uniform Fourier estimates for the pressure commutator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace




namespace Frequency

variable {ι : Type*} [Fintype ι]

def weight (s : ℕ) (k : ℤ × ℤ) := (R k 0)^(s-1)
def derivative (s : ℕ) (k : ℤ × ℤ) := weight s k * Real.sqrt (R k 0)

theorem weight_pos (s : ℕ) (k : ℤ × ℤ) : 0 < weight s k :=
  pow_pos (lt_of_lt_of_le zero_lt_one (one_le k 0)) _

theorem entry_bound {s : ℕ} (hs : 2 ≤ s) {C : ℝ} (pc : 0 ≤ C)
    (k l : ℤ × ℤ) (a : ℝ)
    (decay : |a| * R k l ^ (s+4) ≤ C * min (R k 0) (R l 0)) :
    |a| * (derivative s k - derivative s l)^2 / (weight s k * weight s l) ≤
      (C * (s:ℝ)^2 * 2^s) * (1 / R k l^4) := by
  have h := frequency_weights (one_le k 0) (one_le l 0) (one_le k l) (diff_le k l) hs
  have r : 0 < R k l := lt_of_lt_of_le zero_lt_one (one_le k l)
  have w := mul_pos (weight_pos s k) (weight_pos s l)
  let u := (derivative s k - derivative s l)^2 / (weight s k * weight s l)
  have pu : 0 ≤ u := div_nonneg (sq_nonneg _) w.le
  have t : min (R k 0) (R l 0) * u ≤ (s:ℝ)^2 * (2 * R k l)^s := by
    unfold u
    rw [← mul_div_assoc]
    exact h
  have p := mul_le_mul_of_nonneg_right decay pu
  rw [mul_assoc C] at p
  have v := p.trans (mul_le_mul_of_nonneg_left t pc)
  rw [pow_add,mul_pow] at v
  rw [mul_div_assoc,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos r s)
  change |a| * u * R k l ^ 4 * R k l ^ s ≤ _
  convert v using 1 <;> ring

def Multiplicity (m : ℕ) (k : ι → ℤ × ℤ) : Prop :=
  ∀ p, (Finset.univ.filter (fun j => k j = p)).card ≤ m

theorem sum_modes (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type*) [Fintype ι] (k : ι → ℤ × ℤ), Multiplicity m k →
      ∀ p, (∑ j, 1 / R p (k j)^4) ≤ C := by
  obtain ⟨C,pc,b⟩ := sum_bound
  refine ⟨m*C,by positivity,?_⟩
  intro ι inst k mult p
  let S := Finset.univ.image k
  have maps : ∀ j ∈ Finset.univ, k j ∈ S := fun _ hj => Finset.mem_image_of_mem k hj
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b p S) (Nat.cast_nonneg m))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have r := one_le p q
  calc
    _ = ∑ _j ∈ Finset.univ.filter (fun j => k j = q), 1 / R p q^4 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mult q)) (by positivity)

theorem fourier_error {s : ℕ} (hs : 2 ≤ s) (m : ℕ) {C : ℝ} (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type*) [Fintype ι] (k : ι → ℤ × ℤ), Multiplicity m k →
    ∀ A : ι → ι → ℝ, (∀ i j, A i j = A j i) →
    (∀ i j, |A i j| * R (k i) (k j) ^ (s+4) ≤ C * min (R (k i) 0) (R (k j) 0)) →
    ∀ z : ι → ℝ, let d := derivative s ∘ k
    modePair A (d*z) (d*z) - modePair A (d^2*z) z ≤ K * ∑ i, (weight s (k i)*z i)^2 := by
  obtain ⟨D,pD,b⟩ := sum_modes m
  refine ⟨C * (s:ℝ)^2 * 2^s * D / 2,by positivity,?_⟩
  intro ι inst k mult A sy decay z d
  have row (i) : (∑ j, |A i j| * (d i-d j)^2 /
      (weight s (k i)*weight s (k j))) ≤ C * (s:ℝ)^2 * 2^s * D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (b ι k mult (k i)) (by positivity :
      0 ≤ C * (s:ℝ)^2 * 2^s))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => entry_bound hs pc _ _ _ (decay i j)
  exact (le_abs_self _).trans (double_commutator_bound A sy d z (weight s ∘ k)
    (fun i => weight_pos _ _) row)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
