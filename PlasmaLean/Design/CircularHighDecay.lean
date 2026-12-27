/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSmoothFourier

/-! # Weighted Fourier summation at arbitrary finite regularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory AddCircle

local notation "fc" => AddCircle.fourierCoeffOn Real.two_pi_pos

/-- Integration by parts once per available derivative bounds every
nonzero Fourier coefficient with a common constant. -/
theorem coeff_power_bound (k : ℕ) {g : ℝ → ℂ} (cg : ContDiff ℝ k g)
    (pg : Function.Periodic g (2*π)) :
    ∃ M : ℝ, ∀ n : ℤ, n ≠ 0 → ‖fc g n‖ ≤ M / |(n:ℝ)|^k := by
  induction k generalizing g with
  | zero =>
    refine ⟨‖1/(2*π)‖ * ∫ x in (0:ℝ)..2*π, ‖g x‖,fun n _ => ?_⟩
    rw [pow_zero,div_one]
    exact coeff_bounded g n
  | succ k ih =>
    rw [Nat.cast_succ] at cg
    have c : ContDiff ℝ 1 g := cg.of_le (by simp)
    obtain ⟨M,hM⟩ := ih cg.deriv' (period_deriv pg)
    refine ⟨M,fun n hn => ?_⟩
    rw [coeff_step c pg hn,pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (hM n hn) (abs_nonneg _)

private theorem weighted_tail (m : ℕ) {b : ℤ → ℂ} {M : ℝ}
    (h : ∀ n : ℤ, n ≠ 0 → ‖b n‖ ≤ M / |(n:ℝ)|^(m+2))
    (i : ℕ → ℤ) (hi : ∀ j : ℕ, |(i j:ℝ)| = (j:ℝ)+1) :
    Summable (fun j : ℕ => ‖b (i j)‖) ∧
      Summable (fun j : ℕ => ((j:ℝ)+1)^m * ‖b (i j)‖) := by
  have hs : Summable (fun j : ℕ => M*(1/((j:ℝ)+1)^2)) := by
    simpa using (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))).mul_left M)
  have w : Summable (fun j : ℕ => ((j:ℝ)+1)^m * ‖b (i j)‖) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs
    intro j
    have hn : i j ≠ 0 := by
      intro hz
      have hp : 0 < |(i j:ℝ)| := by rw [hi]; positivity
      simp [hz] at hp
    have hb := h _ hn
    rw [hi,pow_add] at hb
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((j:ℝ)+1)^m)).trans ?_
    apply le_of_eq
    field_simp
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))) w,w⟩

/-- A periodic function with two spare derivatives has a real Fourier
expansion summable with polynomial weight of the requested order. -/
theorem weighted_expansion (m : ℕ) {f : ℝ → ℝ} (cf : ContDiff ℝ (↑(m+2 : ℕ)) f)
    (pf : Function.Periodic f (2*π)) :
    ∃ (c : ℝ) (a : ℕ → ℂ), SummableWaves a ∧
      (Summable fun i : ℕ => ((i:ℝ)+1)^m*‖a (i+1)‖) ∧ ∀ t, f t = c + series a t := by
  let g := fun x => (f x : ℂ)
  have cg : ContDiff ℝ (↑(m+2 : ℕ)) g := Complex.ofRealCLM.contDiff.comp cf
  have pg : Function.Periodic g (2*π) := fun x => congrArg Complex.ofReal (pf x)
  obtain ⟨M,hM⟩ := coeff_power_bound (m+2) cg pg
  obtain ⟨p,wp⟩ := weighted_tail m hM (fun j => j+1)
    (fun j => by simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)])
  obtain ⟨n,wn⟩ := weighted_tail m hM (fun j => -(j+1))
    (fun j => by simp only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)])
  have sb : Summable (fc g) := Summable.of_add_one_of_neg_add_one p.of_norm n.of_norm
  have le (j : ℕ) : ‖folded (fc g) (j+1)‖ ≤ ‖fc g (j+1)‖ + ‖fc g (-(j+1))‖ := by
    unfold folded
    rw [Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans_eq (by rw [RCLike.norm_conj])
  refine ⟨_,_,Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le (p.add n),?_,
    fun t => folded_eval cg.continuous pg sb t⟩
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (wp.add wn)
  intro j
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (le j) (by positivity)

end PlasmaLean.Circular.Construction.Flow.CircleEquation
