/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVariationTime
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Covering a Lipschitz image of a square by balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields Metric
open scoped NNReal

/-- A mesh of step t in each parameter gives a quadratic covering estimate.
The last grid point is retained even when it coincides with the endpoint. -/
theorem layer_grid {F : ℝ × ℝ → Space} {R t : ℝ} {K : ℝ≥0}
    (pR : 0 < R) (lip : LipschitzOnWith K F (Icc 0 R ×ˢ Icc 0 R))
    (pt : 0 < t) (ht : t ≤ 1) :
    ∃ (N : ℕ) (c : Fin N → Space), (N : ℝ) ≤ (R+1)^2/t^2 ∧
      F '' (Icc 0 R ×ˢ Icc 0 R) ⊆ ⋃ j, ball (c j) (((K:ℝ)+1)*t) := by
  let n := ⌊R/t⌋₊ + 1
  let a (i : Fin n) : ℝ := i.val * t
  have mesh (x : ℝ) (hx : x ∈ Icc 0 R) :
      ∃ i : Fin n, a i ∈ Icc 0 R ∧ dist x (a i) ≤ t := by
    let i : Fin n := ⟨⌊x/t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hx.2 pt.le))⟩
    have lo : a i ≤ x := (le_div_iff₀ pt).mp (Nat.floor_le (div_nonneg hx.1 pt.le))
    refine ⟨i, ⟨by unfold a; positivity, lo.trans hx.2⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo)]
    have hi : x < a i + t := by
      simpa only [a, i, add_mul, one_mul] using (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one (x/t))
    linarith
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  refine ⟨n*n, fun j => F (a (e.symm j).1, a (e.symm j).2), ?_, ?_⟩
  · have hn : (n:ℝ) ≤ (R+1)/t := by
      apply (le_div_iff₀ pt).mpr
      have h := (le_div_iff₀ pt).mp (Nat.floor_le (div_nonneg pR.le pt.le))
      simp only [n, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    rw [Nat.cast_mul, ← sq, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hn 2
  · rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
    obtain ⟨i,hi,xi⟩ := mesh x hxy.1
    obtain ⟨j,hj,yj⟩ := mesh y hxy.2
    refine mem_iUnion.mpr ⟨e (i,j), ?_⟩
    simp only [e.symm_apply_apply, mem_ball]
    have d : dist (x,y) (a i,a j) ≤ t := by
      rw [Prod.dist_eq]
      exact max_le xi yj
    refine ((lip.dist_le_mul _ hxy (a i,a j) ⟨hi,hj⟩).trans
      (mul_le_mul_of_nonneg_left d K.coe_nonneg)).trans_lt ?_
    rw [add_mul, one_mul]
    exact lt_add_of_pos_right _ pt

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
