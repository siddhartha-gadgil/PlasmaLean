/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurviveBounds

/-! # A uniform contraction estimate for two depletion trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- On (0,1] the absolute difference of two positive fractions is bounded by
their log difference. -/
theorem fraction_distance {x y : ℝ} (px : 0 < x) (py : 0 < y) (ux : x ≤ 1) (uy : y ≤ 1) :
    |x-y| ≤ |Real.log x-Real.log y| := by
  have aux {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (ua : a ≤ 1) :
      a-b ≤ |Real.log a-Real.log b| := by
    have h := Real.log_le_sub_one_of_pos (div_pos pb pa)
    rw [Real.log_div pb.ne' pa.ne'] at h
    have d : Real.log b-Real.log a+1 ≤ b/a := by linarith only [h]
    have e := (le_div_iff₀ pa).mp d
    calc
      a-b ≤ a*(Real.log a-Real.log b) := by linarith only [e]
      _ ≤ a*|Real.log a-Real.log b| := mul_le_mul_of_nonneg_left (le_abs_self _) pa.le
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ua
  exact abs_sub_le_iff.mpr ⟨aux px py ux,by rw [abs_sub_comm]; exact aux py px uy⟩

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : A × B → ℝ} {u u' : ℝ → A → ℝ} {v v' : ℝ → B → ℝ} {q S t : ℝ}
    (d : Depletion μ ν q S k u v) (e : Depletion μ ν q S k u' v')

include d

/-- Logarithms remove the damping term from the difference equation. -/
theorem log_deriv (ht : t ∈ Icc 0 S) (x : A) :
    HasDerivAt (fun s => Real.log (u s x)) (-(q/2)*marginal ν k v t x) t := by
  have p : 0 < u t x := (by norm_num : (0:ℝ) < 0.42).trans_le (d.fraction ht x).1
  convert (d.loss₁ t ht x).log p.ne' using 1
  unfold marginal
  field_simp

/-- The marginal at every incident point is a genuine integral. -/
theorem marginal_int (ht : t ∈ Icc 0 S) (x : A) :
    Integrable (fun y => k (x,y)*v t y) ν := by
  have m : Measurable (fun y => k (x,y)) :=
    d.kernel.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound (m.mul (d.dv t ht).1).aestronglyMeasurable 16.9 ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (d.range _).1 ((d.dv t ht).2 y))]
  exact (mul_le_of_le_one_right (d.range _).1 (d.flip.upper ht y)).trans (d.range _).2

include e

/-- The log derivatives differ by at most 0.0845 times an error bound on the
opposite species. -/
theorem derivative_distance {L : ℝ} (pL : 0 ≤ L) (ht : t ∈ Icc 0 S)
    (bound : ∀ y, |v t y-v' t y| ≤ L) (x : A) :
    |-(q/2)*marginal ν k v t x - -(q/2)*marginal ν k v' t x| ≤ 0.0845*L := by
  have h : |marginal ν k v t x-marginal ν k v' t x| ≤ 16.9*L := by
    unfold marginal
    rw [← integral_sub (marginal_int d ht x) (marginal_int e ht x),← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le_const (C := 16.9*L) ?_)
      (by rw [probReal_univ,mul_one])
    filter_upwards with y
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (d.range _).1]
    exact mul_le_mul (d.range _).2 (bound y) (abs_nonneg _) (by norm_num)
  have r : 0 ≤ q/2 := by linarith only [d.scale.1]
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg r]
  refine le_trans (mul_le_mul_of_nonneg_left h r) ?_
  linarith only [mul_le_mul_of_nonneg_right d.scale.2 pL]

/-- The entire ten-second pulse contracts the uniform opposite-species error.
The derivative estimate costs no factor for the already surviving fraction. -/
theorem contract_first {L : ℝ} (pL : 0 ≤ L)
    (bound : ∀ r ∈ Icc 0 S, ∀ y, |v r y-v' r y| ≤ L) (ht : t ∈ Icc 0 S) (x : A) :
    |u t x-u' t x| ≤ 0.845*L := by
  let f := fun s => Real.log (u s x)-Real.log (u' s x)
  let g := fun s => -(q/2)*marginal ν k v s x - -(q/2)*marginal ν k v' s x
  have df (r) (hr : r ∈ Icc 0 S) : HasDerivAt f (g r) r :=
    (log_deriv d hr x).sub (log_deriv e hr x)
  rcases ht.1.eq_or_lt with a|a
  · subst t
    rw [d.init₁,e.init₁,sub_self,abs_zero]
    positivity
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope f g a
    (fun r hr => (df r (sub hr)).continuousAt.continuousWithinAt)
    (fun r hr => df r (sub (Ioo_subset_Icc_self hr)))
  rw [show f 0 = 0 by simp only [f,d.init₁,e.init₁,sub_self],sub_zero,sub_zero] at h
  have b := sub (Ioo_subset_Icc_self hs)
  have y : |g s| ≤ 0.0845*L := derivative_distance d e pL b (bound _ b) x
  have p : 0 < u t x := (by norm_num : (0:ℝ) < 0.42).trans_le (d.fraction ht x).1
  have q : 0 < u' t x := (by norm_num : (0:ℝ) < 0.42).trans_le (e.fraction ht x).1
  refine le_trans (fraction_distance p q (d.upper ht x) (e.upper ht x)) ?_
  change |f t| ≤ _
  rw [← (eq_div_iff a.ne').mp h,abs_mul,abs_of_pos a]
  exact (mul_le_mul y (ht.2.trans d.duration.2) a.le (by positivity)).trans_eq (by ring)

/-- Pointwise uniqueness, simultaneously for all times and both species.
Iterating the error contraction suffices even on an unbounded velocity space. -/
theorem unique_survival (ht : t ∈ Icc 0 S) : u t = u' t ∧ v t = v' t := by
  have h (n : ℕ) : (∀ s ∈ Icc 0 S, ∀ x, |u s x-u' s x| ≤ 0.845^n) ∧
      (∀ s ∈ Icc 0 S, ∀ y, |v s y-v' s y| ≤ 0.845^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      constructor
      · intro s hs x
        rw [abs_sub_le_iff]
        constructor <;> linarith only [(d.du s hs).2 x,(e.du s hs).2 x,d.upper hs x,e.upper hs x]
      · intro s hs y
        rw [abs_sub_le_iff]
        constructor <;> linarith only [(d.dv s hs).2 y,(e.dv s hs).2 y,
          d.flip.upper hs y,e.flip.upper hs y]
    | succ n ih =>
      rw [pow_succ']
      exact ⟨fun _ hs => contract_first d e (by positivity) ih.2 hs,
        fun _ hs => contract_first d.flip e.flip (by positivity) ih.1 hs⟩
  have eq {a b : ℝ} (r : ∀ n : ℕ, |a-b| ≤ 0.845^n) : a = b := by
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 0.845) (by norm_num)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto l (Filter.Eventually.of_forall r)))
  exact ⟨funext fun x => eq fun n => (h n).1 t ht x,
    funext fun y => eq fun n => (h n).2 t ht y⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
