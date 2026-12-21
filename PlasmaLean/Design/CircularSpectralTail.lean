/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMeanBounds

/-! # Uniform spectral truncation error from a weighted coefficient sum -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation

/-- After retaining modes one through N, every omitted mode has weight
at least (N+1)^m. This gives a pointwise estimate independent of angle. -/
theorem series_tail {a : ℕ → ℂ} {m : ℕ} {M : ℝ}
    (h : Summable fun i : ℕ => ((i:ℝ)+1)^m*‖a (i+1)‖)
    (b : (∑' i : ℕ, ((i:ℝ)+1)^m*‖a (i+1)‖) ≤ M) (N : ℕ) (t : ℝ) :
    |series a t - ∑ i ∈ Finset.range N, (a (i+1)*wave (i+1) t).re| ≤ M/((N:ℝ)+1)^m := by
  have ha : SummableWaves a := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ h
    intro i
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))
  let f := fun i : ℕ => (a (i+1)*wave (i+1) t).re
  have hs : Summable f := ha.eval t
  have ht := (summable_nat_add_iff N).mpr hs
  unfold series
  rw [← hs.sum_add_tsum_nat_add N,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < ((N:ℝ)+1)^m),mul_comm,← tsum_mul_left]
  refine le_trans ?_ b
  refine Summable.tsum_le_tsum_of_inj (fun i => i+N) (fun _ _ he => Nat.add_right_cancel he)
    (fun i _ => by positivity) ?_ (ht.norm.mul_left _) h
  intro i
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · gcongr
    exact Nat.le_add_left _ _
  · unfold f
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one])

end PlasmaLean.Circular.Construction.Flow.CircleEquation
