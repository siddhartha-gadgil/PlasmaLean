/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnGaussianMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Panel enclosures for full-Gaussian moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace


variable {a kl ku wl wu : ℕ → ℝ} {m n : ℕ} {T d t : ℝ}

/-- A panel enclosure integrates to a pair of finite sums with exact widths. -/
theorem panel_integral {f : ℝ → ℝ} {l u : ℕ → ℝ}
    (mn : m ≤ n) (left : a m = 8) (right : a n = 90) (mono : Monotone a)
    (cf : Continuous f) (bounds : ∀ i ∈ Finset.Ico m n,
      ∀ x ∈ Icc (a i) (a (i+1)), f x ∈ Icc (l i) (u i)) :
    (∫ x in (8:ℝ)..90, f x) ∈ Icc (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * l i)
      (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * u i) := by
  rw [← left, ← right, ← intervalIntegral.sum_integral_adjacent_intervals_Ico mn
    (fun i _ => cf.intervalIntegrable (a i) (a (i+1)))]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (mono (Nat.le_succ i))
        (intervalIntegrable_const (c := l i)) (cf.intervalIntegrable _ _ (μ := volume))
        (fun x hx => (bounds i hi x hx).1)
  · refine Finset.sum_le_sum fun i hi => ?_
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (mono (Nat.le_succ i))
        (cf.intervalIntegrable _ _ (μ := volume)) (intervalIntegrable_const (c := u i))
        (fun x hx => (bounds i hi x hx).2)

private theorem window_average {k : ℝ → ℝ} (ht : 0 < T)
    (off : ∀ x ∉ Ioo (8:ℝ) 90, k x = 0) :
    average T k = ∫ x in (8:ℝ)..90, gammaWeight (x/T)/T * k x := by
  rw [physical_density ht, intervalIntegral.integral_of_le (by norm_num : (8:ℝ) ≤ 90)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => lt_trans (by norm_num) hx.1) ?_
  intro x hx
  rw [off x fun h => hx.2 ⟨h.1,h.2.le⟩, mul_zero]

/-- The four untruncated product-law bounds from a finite physical-energy
partition. The supplied kernel includes the relative-energy acceptance, hence
a panel not contained in the plateau can use a zero kernel lower bound. -/
theorem panel_moments {k : ℝ → ℝ} (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    (uT : T ≤ 15.01) (ck : Continuous k) (off : ∀ x ∉ Ioo (8:ℝ) 90, k x = 0)
    (mn : m ≤ n) (left : a m = 8) (right : a n = 90) (mono : Monotone a)
    (bounds : ∀ i ∈ Finset.Ico m n, 0 ≤ kl i ∧ 0 ≤ wl i ∧
      ∀ E ∈ Icc (a i) (a (i+1)), k E ∈ Icc (kl i) (ku i) ∧
        gammaWeight (E/T)/T ∈ Icc (wl i) (wu i)) :
    (∫ p, incoming d t T p*k (relative d t p)) ∈
      Icc (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wl i * kl i))
        (∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wu i * ku i)) ∧
    (∫ p, incoming d t T p*k (relative d t p)^2) ≤
      ∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wu i * ku i ^ 2) ∧
    (∫ p, incoming d t T p*(k (relative d t p)*(d*‖p.1‖^2+t*‖p.2‖^2))) ≤
      ∑ i ∈ Finset.Ico m n, (a (i+1)-a i) * (wu i * (ku i * (a (i+1) + 3*15.01/2))) := by
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (8:ℝ) 90) ck.continuousOn
  have bk (x : ℝ) : |k x| ≤ max B 0 := by
    by_cases hx : x ∈ Ioo (8:ℝ) 90
    · rw [← Real.norm_eq_abs]
      exact (hb _ (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    · simp [off x hx]
  obtain ⟨m1,m2,m3⟩ := kernel_moments hd ht hT ck.measurable bk
  rw [m1, m2, m3, window_average hT off,
    window_average (k := fun E => k E ^ 2) hT (fun x hx => by simp [off x hx]),
    window_average (k := fun E => k E * E) hT (fun x hx => by simp [off x hx])]
  have cw : Continuous (fun E => gammaWeight (E/T)/T) := by unfold gammaWeight; fun_prop
  refine ⟨panel_integral mn left right mono (cw.mul ck) ?_, ?_, ?_⟩
  · intro i hi x hx
    obtain ⟨l,r,h⟩ := bounds i hi
    obtain ⟨p,q⟩ := h x hx
    exact ⟨mul_le_mul q.1 p.1 l (r.trans q.1),
      mul_le_mul q.2 p.2 (l.trans p.1) ((r.trans q.1).trans q.2)⟩
  · refine (panel_integral (l := fun _ => 0) mn left right mono (cw.mul (ck.pow 2)) ?_).2
    intro i hi x hx
    obtain ⟨l,r,h⟩ := bounds i hi
    obtain ⟨p,q⟩ := h x hx
    exact ⟨mul_nonneg (r.trans q.1) (sq_nonneg _),
      mul_le_mul q.2 (pow_le_pow_left₀ (l.trans p.1) p.2 2) (sq_nonneg _)
        ((r.trans q.1).trans q.2)⟩
  · have c : Continuous (fun E => gammaWeight (E/T)/T * (k E * E)) := cw.mul (ck.mul continuous_id')
    have c' : Continuous (fun E => gammaWeight (E/T)/T * k E * (3*T/2)) := (cw.mul ck).mul continuous_const
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      (c.intervalIntegrable _ _) (c'.intervalIntegrable _ _)]
    refine (panel_integral (l := fun _ => 0) mn left right mono
      (c.add c') ?_).2
    intro i hi x hx
    obtain ⟨l,r,h⟩ := bounds i hi
    obtain ⟨p,q⟩ := h x hx
    have px : 0 ≤ x := le_trans (by rw [left]; norm_num : 0 ≤ a m)
      ((mono (Finset.mem_Ico.mp hi).1).trans hx.1)
    have s : 0 ≤ x + 3*T/2 := by positivity
    change gammaWeight (x/T)/T * (k x*x) + gammaWeight (x/T)/T*k x*(3*T/2) ∈ _
    rw [show gammaWeight (x/T)/T * (k x*x) + gammaWeight (x/T)/T*k x*(3*T/2) =
      gammaWeight (x/T)/T * (k x * (x + 3*T/2)) by ring]
    exact ⟨mul_nonneg (r.trans q.1) (mul_nonneg (l.trans p.1) s),
      mul_le_mul q.2 (mul_le_mul p.2 (add_le_add hx.2 (by linarith)) s
        ((l.trans p.1).trans p.2)) (mul_nonneg (l.trans p.1) s)
          ((r.trans q.1).trans q.2)⟩

/-- Keep a panel's full lower estimate only inside the acceptance plateau. -/
def plateauLower (a kl : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 9 ≤ a i ∧ a (i+1) ≤ 81 then kl i else 0

/-- Turn microscopic bounds into the hypotheses of the panel theorem. -/
theorem accepted_panels {h k : ℝ → ℝ}
    (range : ∀ E, h E ∈ Icc 0 1) (plateau : ∀ E ∈ Icc (9:ℝ) 81, h E = 1)
    (bounds : ∀ i ∈ Finset.Ico m n, 0 ≤ kl i ∧ 0 ≤ wl i ∧
      ∀ E ∈ Icc (a i) (a (i+1)), k E ∈ Icc (kl i) (ku i) ∧
        gammaWeight (E/T)/T ∈ Icc (wl i) (wu i)) :
    ∀ i ∈ Finset.Ico m n, 0 ≤ plateauLower a kl i ∧ 0 ≤ wl i ∧
      ∀ E ∈ Icc (a i) (a (i+1)), h E * k E ∈ Icc (plateauLower a kl i) (ku i) ∧
        gammaWeight (E/T)/T ∈ Icc (wl i) (wu i) := by
  intro i hi
  obtain ⟨l,w,b⟩ := bounds i hi
  refine ⟨?_, w, ?_⟩
  · unfold plateauLower
    split
    · exact l
    · exact le_rfl
  intro E he
  obtain ⟨p,q⟩ := b E he
  refine ⟨⟨?_, (mul_le_of_le_one_left (l.trans p.1) (range E).2).trans p.2⟩,q⟩
  unfold plateauLower
  split
  · rename_i z
    rw [plateau E ⟨z.1.trans he.1, he.2.trans z.2⟩, one_mul]
    exact p.1
  · exact mul_nonneg (range E).1 (l.trans p.1)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
