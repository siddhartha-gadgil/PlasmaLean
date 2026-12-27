/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-! # Continuous-time rate from consecutive Lipschitz steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set MeasureTheory
open scoped NNReal Interval

/-- Joining matching steps preserves their common Lipschitz constant. Hence the accumulated
change over any finite time interval starting at zero is the integral of the rate. -/
theorem glue_rate {h : ℝ} {C : ℝ≥0} (F : ℕ → ℝ → ℝ) (ph : 0 < h)
    (join : ∀ n, F (n+1) 0 = F n h)
    (lip : ∀ n, LipschitzOnWith C (F n) (Icc 0 h)) :
    ∃ g : ℝ → ℝ, (∀ (n : ℕ) t, t ∈ Icc 0 h → g (n*h+t) = F n t) ∧
      LipschitzOnWith C g (Ici 0) ∧ ∀ T ≥ 0, IntervalIntegrable (deriv g) volume 0 T ∧
        (∫ t in (0:ℝ)..T, deriv g t) = g T - g 0 := by
  let g : ℝ → ℝ := fun u => F ⌊u/h⌋₊ (u - (⌊u/h⌋₊:ℝ)*h)
  have step (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (th : t < h) : g (n*h+t) = F n t := by
    have fl : ⌊((n:ℝ)*h+t)/h⌋₊ = n := by
      apply (Nat.floor_eq_iff (by positivity)).mpr
      exact ⟨(le_div_iff₀ ph).mpr (by linarith), (div_lt_iff₀ ph).mpr (by linarith)⟩
    simp only [g, fl, add_sub_cancel_left]
  have glue (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 h) : g (n*h+t) = F n t := by
    rcases ht.2.eq_or_lt with rfl | th
    · rw [show (n:ℝ)*t+t = ((n+1:ℕ):ℝ)*t+0 by push_cast; ring,
          step (n+1) 0 le_rfl ph, join]
    exact step n t ht.1 th
  have one (n : ℕ) (x y : ℝ) (hx : (n:ℝ)*h ≤ x) (xy : x ≤ y)
      (hy : y ≤ (n:ℝ)*h+h) : dist (g x) (g y) ≤ C * dist x y := by
    have trans (z : ℝ) (hz : z - n*h ∈ Icc 0 h) : g z = F n (z-n*h) := by
      simpa using glue n _ hz
    have a : x - n*h ∈ Icc 0 h := ⟨by linarith, by linarith⟩
    have b : y - n*h ∈ Icc 0 h := ⟨by linarith, by linarith⟩
    rw [trans x a, trans y b]
    simpa using (lip n).dist_le_mul _ a _ b
  have upto (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y)
      (hy : y ≤ (n:ℝ)*h) : dist (g x) (g y) ≤ C * dist x y := by
    induction n generalizing y with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hy
      rw [show x = y by linarith]
      simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hy
      rcases le_total y (n*h) with a | a
      · exact ih y xy a
      rcases le_total (n*h) x with b | b
      · exact one n x y b xy hy
      refine (dist_triangle _ (g (n*h)) _).trans ?_
      refine (add_le_add (ih _ b le_rfl) (one n _ _ le_rfl a hy)).trans ?_
      rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr b), abs_of_nonpos (sub_nonpos.mpr a),
        abs_of_nonpos (sub_nonpos.mpr xy)]
      exact le_of_eq (by ring)
  have bound (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y) : dist (g x) (g y) ≤ C * dist x y := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y/h)
    exact upto n x y hx xy ((div_lt_iff₀ ph).mp hn).le
  have glob : LipschitzOnWith C g (Ici 0) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro x hx y hy
    rcases le_total x y with a | a
    · exact bound x y hx a
    rw [dist_comm, dist_comm x y]
    exact bound y x hy a
  refine ⟨g, glue, glob, fun T hT => ?_⟩
  have ac : AbsolutelyContinuousOnInterval g 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := C)
    rw [uIcc_of_le hT]
    exact glob.mono Icc_subset_Ici_self
  exact ⟨ac.intervalIntegrable_deriv, ac.integral_deriv_eq_sub⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
