/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPull

/-! # Avoiding both excluded sets on each side of a winding -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open MeasureTheory Set

theorem avoid_gaps {a h : ℝ} (hp : 0 < h) {s t : Set ℝ}
    (hs : volume s ≤ ENNReal.ofReal (h/10))
    (ht : volume t ≤ ENNReal.ofReal (2*h/10))
    {g : ℝ → ℝ} (hg : AntilipschitzWith 2 g) :
    (∃ x ∈ Ioo a (a+h), x ∉ s ∧ g x ∉ t) ∧ (∃ x ∈ Ioo (a-h) a, x ∉ s ∧ g x ∉ t) := by
  have small : volume (s ∪ g ⁻¹' t) < ENNReal.ofReal h := by
    refine (measure_union_le _ _).trans_lt ((add_le_add hs ((pull_bound hg t).trans
      (mul_le_mul_right ht 2))).trans_lt ?_)
    rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
  have pick (u v : ℝ) (e : v-u = h) : ∃ x ∈ Ioo u v, x ∉ s ∧ g x ∉ t := by
    have n : ¬ Ioo u v ⊆ s ∪ g ⁻¹' t := by
      intro i
      have w := (measure_mono i).trans_lt small
      rw [Real.volume_Ioo,e] at w
      exact (lt_irrefl _ w)
    obtain ⟨x,hx,ne⟩ := not_subset.mp n
    exact ⟨x,hx,fun m => ne (.inl m),fun m => ne (.inr m)⟩
  exact ⟨pick _ _ (by ring),pick _ _ (by ring)⟩

end PlasmaLean.Circular.CoilControl
