/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDomination

/-! # Local replacements preserving domination -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F G : ℝ × ℝ → ℝ}
  {q : ℝ × ℝ} {r : ℝ}

private theorem Dominated.crossing (h : Dominated A F)
    (edge : ∀ x ∈ Metric.sphere q r, G x ≤ F x)
    (localG : ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
      ∀ z ∈ Metric.closedBall q r, G y - G x ≤ ‖A z (y-x)‖)
    {x y : ℝ × ℝ} {M : ℝ} (hx : x ∉ Metric.closedBall q r)
    (hy : y ∈ Metric.closedBall q r) (b : ∀ z ∈ segment ℝ x y, ‖A z (y-x)‖ ≤ M) :
    G y - F x ≤ M := by
  have c : Continuous (fun t : ℝ => dist (AffineMap.lineMap x y t) q) := by
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn (b := 1) (show
      r ∈ Icc (dist (AffineMap.lineMap x y (1 : ℝ)) q)
        (dist (AffineMap.lineMap x y (0 : ℝ)) q) by
    simp only [AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]
    exact ⟨Metric.mem_closedBall.mp hy,(not_le.mp (mt Metric.mem_closedBall.mpr hx)).le⟩)
  let w := AffineMap.lineMap x y t
  have ew : dist w q = r := e
  have hw : w ∈ segment ℝ x y := lineMap_mem_segment ℝ x y ht
  have sub : segment ℝ x w ⊆ segment ℝ x y :=
    (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw
  have left : F w - F x ≤ t*M := by
    apply h
    intro z hz
    have a : w - x = t • (y-x) := by simp [w,AffineMap.lineMap_apply_module']
    rw [a,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (b z (sub hz)) ht.1
  have right : G y - G w ≤ (1-t)*M := by
    refine (localG w (Metric.mem_closedBall.mpr ew.le) y hy y hy).trans ?_
    have a : y-w = (1-t) • (y-x) := by
      simp only [w,AffineMap.lineMap_apply_module',sub_smul,one_smul]
      abel
    rw [a,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (b y (right_mem_segment ℝ x y)) (sub_nonneg.mpr ht.2)
  linarith [edge w (Metric.mem_sphere.mpr ew)]

open scoped Classical in
theorem Dominated.bump (h : Dominated A F) (_hr : 0 < r)
    (edge : ∀ x ∈ Metric.sphere q r, G x ≤ F x)
    (localG : ∀ x ∈ Metric.closedBall q r, ∀ y ∈ Metric.closedBall q r,
      ∀ z ∈ Metric.closedBall q r, G y - G x ≤ ‖A z (y-x)‖) :
    Dominated A (fun x => if x ∈ Metric.closedBall q r then max (F x) (G x) else F x) := by
  intro x y M b
  have a := h x y M b
  dsimp only
  by_cases hy : y ∈ Metric.closedBall q r
  · rw [ite_eq_left hy,sub_le_iff_le_add,max_le_iff,← sub_le_iff_le_add,← sub_le_iff_le_add]
    by_cases hx : x ∈ Metric.closedBall q r
    · rw [ite_eq_left hx]
      exact ⟨(sub_le_sub_left (le_max_left _ _) _).trans a,
        (sub_le_sub_left (le_max_right _ _) _).trans
          ((localG x hx y hy y hy).trans (b y (right_mem_segment ℝ x y)))⟩
    rw [ite_eq_right hx]
    exact ⟨a,h.crossing edge localG hx hy b⟩
  rw [ite_eq_right hy]
  split
  · exact (sub_le_sub_left (le_max_left _ _) _).trans a
  exact a

end PlasmaLean.Circular.Construction.Flow
