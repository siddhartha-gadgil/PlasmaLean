/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Summing collar bounds for unbounded speeds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.ThermalTail

open Set MeasureTheory

/-- When the collar is too wide the mass estimate alone suffices.
The cost of this alternative is absorbed by the same second moment. -/
theorem bin_bound {H C K L width v m y : ℝ}
    (pc : 0 ≤ C) (pk : 0 ≤ K) (ph : 0 ≤ H) (pl : 0 < L) (pw : 0 < width)
    (pv : 1 ≤ v) (pm : 0 ≤ m) (mass : y ≤ m)
    (thin : 5*C*v/L ≤ width → y ≤ m * (C*v/L) + (K*v^2/L)*H*m/3) :
    y ≤ ((C+5*C/width)+K*H/3)/L * (m*v^2) := by
  have p : 0 < v := by linarith
  have large : m*(5*C*v/L)/width ≤ (5*C/width)/L*(m*v^2) := by
    field_simp
    exact le_mul_of_one_le_right (mul_nonneg pm pc) pv
  by_cases h : 5*C*v/L ≤ width
  · have lin : m*(C*v/L) ≤ C/L*(m*v^2) := by
      field_simp
      exact le_mul_of_one_le_right (mul_nonneg pm pc) pv
    refine (thin h).trans ?_
    have k : (K*v^2/L)*H*m/3 = (K*H/3)/L*(m*v^2) := by ring
    rw [k, add_div, add_div, add_mul, add_mul]
    exact add_le_add_left (lin.trans (le_add_of_nonneg_right (by positivity))) _
  · have high : m ≤ m*(5*C*v/L)/width := by
      rw [le_div_iff₀ pw]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) pm
    refine (mass.trans (high.trans large)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith [show 0 ≤ K*H/3 by positivity]) pl.le) (by positivity)

/-- First-contact estimate for a countable cover of launches. For speed
in the nth bin use n+1 as the upper endpoint. No disjointness is needed.
For the energy fraction one may take the measure weighted by birth energy. -/
theorem averaged {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {launch bad : Set X} {bin : ℕ → Set X} {M : ℕ → ℝ} {H C K L width : ℝ}
    (pc : 0 ≤ C) (pk : 0 ≤ K) (ph : 0 ≤ H) (pl : 0 < L) (pw : 0 < width)
    (fin : ∀ n, μ (launch ∩ bin n) ≠ ⊤) (cover : launch ⊆ ⋃ n, bin n)
    (mass : ∀ n, μ.real (launch ∩ bin n) ≤ M n)
    (moment : Summable (fun n => M n * ((n : ℝ)+1)^2))
    (thin : ∀ n : ℕ, 5*C*((n : ℝ)+1)/L ≤ width →
      μ.real (launch ∩ bin n ∩ bad) ≤
        M n * (C*((n : ℝ)+1)/L) + (K*((n : ℝ)+1)^2/L)*H*M n/3) :
    μ.real (launch ∩ bad) ≤ ((C+5*C/width)+K*H/3)*(∑' n, M n*((n : ℝ)+1)^2)/L := by
  let R := ((C+5*C/width)+K*H/3)/L
  have pm (n : ℕ) := measureReal_nonneg.trans (mass n)
  have pos (n : ℕ) : 0 ≤ R * (M n * ((n : ℝ)+1)^2) := by
    have := pm n
    unfold R
    positivity
  rw [← div_mul_eq_mul_div, ← tsum_mul_left]
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg pos)
  rw [ENNReal.ofReal_tsum_of_nonneg pos (moment.mul_left R)]
  have sub : launch ∩ bad ⊆ ⋃ n, launch ∩ bin n ∩ bad := by
    rintro x ⟨lx,bx⟩
    obtain ⟨n,h⟩ := mem_iUnion.mp (cover lx)
    exact mem_iUnion.mpr ⟨n,⟨lx,h⟩,bx⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  apply tsum_le_tsum
  intro n
  have f : μ (launch ∩ bin n) ≠ ⊤ := fin n
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top f (measure_mono inter_subset_left))
    (pos n)]
  exact bin_bound pc pk ph pl pw (by simp) (pm n)
    ((measureReal_mono inter_subset_left f).trans (mass n)) (thin n)

end PlasmaLean.Circular.ThermalTail
