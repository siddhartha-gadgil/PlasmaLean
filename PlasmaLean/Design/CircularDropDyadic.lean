/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # From dyadic pressure bands to density at zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory Filter Topology

/-- A negligible fraction in all small dyadic bands gives density zero
on initial intervals, even without a measurability assumption. -/
theorem dyadic_density {s : Set ℝ}
    (band : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (s ∩ Ioc (h/2) h) ≤ ENNReal.ofReal (ε*h)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (s ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε*h) := by
  intro ε he
  obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (band (ε/4) (by positivity))
  have bound (n : ℕ) (h : ℝ) (hp : 0 < h) (hs : h < δ) :
      volume (s ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε/2*h + (1/2)^n*h) := by
    induction n generalizing h with
    | zero =>
      apply (measure_mono (inter_subset_right (s := s) (t := Ioc 0 h))).trans
      rw [Real.volume_Ioc]
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero,one_mul,sub_zero]
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      have sub : s ∩ Ioc 0 h ⊆ (s ∩ Ioc 0 (h/2)) ∪ (s ∩ Ioc (h/2) h) := by
        rintro x ⟨hx,h0,h1⟩
        rcases le_or_gt x (h/2) with a|a
        · exact Or.inl ⟨hx,h0,a⟩
        · exact Or.inr ⟨hx,a,h1⟩
      have upper : volume (s ∩ Ioc (h/2) h) ≤ ENNReal.ofReal (ε/4*h) :=
        small (show h ∈ Ioo 0 δ from ⟨hp,hs⟩)
      refine (measure_mono sub).trans ((measure_union_le _ _).trans
        ((add_le_add (ih (h/2) (by positivity) (by linarith)) upper).trans ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      exact le_of_eq (by ring)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos he) (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from hδ)] with h hh
  refine (bound n h hh.1 hh.2).trans (ENNReal.ofReal_le_ofReal ?_)
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hn.le hh.1.le) _)
    (le_of_eq (by ring))

end PlasmaLean.Circular.CoilControl
