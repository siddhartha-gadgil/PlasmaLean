/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.PulseBudget

/-! # Signed rate of a sliding energy observation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set MeasureTheory Contract
open scoped Interval

/-- Forward observation of width h, starting at time T. -/
def windowMean (E : ℝ → ℝ) (h T : ℝ) := (∫ t in T..T+h, E t)/h

/-- The signed loss rate of a moving average is the difference between
its trailing and leading samples divided by the window length. This follows
by translation and cancellation of integrals, even for histories with jumps. -/
theorem average_rate {E : ℝ → ℝ} {H h ε E₀ : ℝ}
    (m : Measurable E) (pH : 0 ≤ H) (ph : 0 < h)
    (bd : ∀ t ∈ Icc 0 (H+h), E t ∈ Icc ((1-ε)*E₀) E₀) :
    ∃ p : PulseRate H, (∀ t, p.rate t = (E t - E (t+h))/h) ∧
      ∀ T ∈ Icc 0 H, p.total T = windowMean E h 0 - windowMean E h T ∧
        |p.total T| ≤ ε*E₀ ∧ windowMean E h T ∈ Icc ((1-ε)*E₀) E₀ := by
  have integr {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ H+h) :
      IntervalIntegrable E volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab).mpr
    refine (integrableOn_const (C := max (-((1-ε)*E₀)) E₀) isCompact_Icc.measure_lt_top.ne).mono'
      m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨lo,hi⟩ := bd t ⟨ha.trans ht.1, ht.2.trans hb⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg lo).trans (le_max_left _ _)),
      hi.trans (le_max_right _ _)⟩
  have left (T) (ht : T ∈ Icc 0 H) : IntervalIntegrable E volume 0 T :=
    integr le_rfl ht.1 (ht.2.trans (le_add_of_nonneg_right ph.le))
  have right (T) (ht : T ∈ Icc 0 H) : IntervalIntegrable E volume h (T+h) :=
    integr ph.le (le_add_of_nonneg_left ht.1) (add_le_add_left ht.2 h)
  have shift (T) (ht : T ∈ Icc 0 H) :
      IntervalIntegrable (fun t => E (t+h)) volume 0 T := by
    simpa using (right T ht).comp_add_right h
  have win (T) (ht : T ∈ Icc 0 H) : IntervalIntegrable E volume T (T+h) :=
    integr ht.1 (le_add_of_nonneg_right ph.le) (add_le_add_left ht.2 h)
  have limits (T) (ht : T ∈ Icc 0 H) : windowMean E h T ∈ Icc ((1-ε)*E₀) E₀ := by
    have hb (x) (hx : x ∈ Icc T (T+h)) :=
      bd x ⟨ht.1.trans hx.1, hx.2.trans (add_le_add_left ht.2 h)⟩
    have lo := intervalIntegral.integral_mono_on (le_add_of_nonneg_right ph.le)
      intervalIntegrable_const (win T ht) (fun x hx => (hb x hx).1)
    have hi := intervalIntegral.integral_mono_on (le_add_of_nonneg_right ph.le)
      (win T ht) intervalIntegrable_const (fun x hx => (hb x hx).2)
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] at lo hi
    exact ⟨(le_div_iff₀ ph).mpr lo, (div_le_iff₀ ph).mpr hi⟩
  have last : H ∈ Icc 0 H := ⟨pH,le_rfl⟩
  refine ⟨⟨_, ((left H last).sub (shift H last)).div_const h⟩, fun _ => rfl, ?_⟩
  intro T ht
  have start : IntervalIntegrable E volume 0 h := integr le_rfl ph.le (le_add_of_nonneg_left pH)
  have eq : (∫ t in (0:ℝ)..T, (E t - E (t+h))/h) = windowMean E h 0 - windowMean E h T := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (left T ht) (shift T ht),
      intervalIntegral.integral_comp_add_right,zero_add,windowMean,zero_add,windowMean,← sub_div]
    congr 1
    linarith only [intervalIntegral.integral_add_adjacent_intervals start (right T ht),
      intervalIntegral.integral_add_adjacent_intervals (left T ht) (win T ht)]
  refine ⟨eq, ?_, limits T ht⟩
  change |∫ t in (0:ℝ)..T, (E t - E (t+h))/h| ≤ _
  rw [eq]
  obtain ⟨a,b⟩ := limits 0 ⟨le_rfl,pH⟩
  obtain ⟨c,d⟩ := limits T ht
  exact abs_le.mpr ⟨by linarith only [a,d], by linarith only [b,c]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
