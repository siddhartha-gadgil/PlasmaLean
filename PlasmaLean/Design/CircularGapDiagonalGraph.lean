/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDiagonal

/-! # Selecting a period zero by separate slopes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

theorem diagonal_zero {s t : Set ℝ} {B : ℝ × ℝ → ℝ} {k : ℝ≥0}
    (hk : k < 1)
    (row : ∀ y ∈ t, SlopeBand k (fun x => -B (x,y)) s)
    (col : ∀ x ∈ s, SlopeBand k (fun y => B (x,y)) t) :
    ∃ r : ℝ → ℝ, LipschitzWith k r ∧
    ∀ x ∈ s, ∀ y ∈ t, (B (x,y) = 0 ↔ r (x+y) = y-x) := by
  obtain ⟨F,hF,eq⟩ := (diagonal_lip row col).extend_real
  have c (u : ℝ) : ContractingWith k (fun v => F (u,v)) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [Prod.dist_eq,dist_nonneg] using hF.dist_le_mul (u,x) (u,y)
  let r := fun u => ContractingWith.fixedPoint _ (c u)
  have fix (u) : F (u,r u) = r u := (c u).fixedPoint_isFixedPt
  refine ⟨r,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro u v
    have e := hF.dist_le_mul (u,r u) (v,r v)
    rw [fix,fix,Prod.dist_eq] at e
    rcases le_total (dist (r u) (r v)) (dist u v) with d|d
    · rwa [max_eq_left d] at e
    rw [max_eq_right d] at e
    have h : (k : ℝ) < 1 := by exact_mod_cast hk
    by_contra! bad
    exact (not_lt_of_ge e) (mul_lt_of_lt_one_left
      ((mul_nonneg k.coe_nonneg dist_nonneg).trans_lt bad) h)
  intro x hx y hy
  have d : diagonalPoint (x+y,y-x) = (x,y) := by unfold diagonalPoint; dsimp; congr 1 <;> ring
  have e : y-x-B (diagonalPoint (x+y,y-x)) = F (x+y,y-x) :=
    eq (show (x+y,y-x) ∈ diagonalPoint ⁻¹' (s ×ˢ t) from by rw [mem_preimage,d]; exact ⟨hx,hy⟩)
  rw [d] at e
  constructor
  · intro z
    exact ((c (x+y)).fixedPoint_unique (x := y-x) (show F (x+y,y-x) = y-x by linarith)).symm
  intro z
  have f := fix (x+y)
  rw [z] at f
  linarith

theorem diagonal_component {r : ℝ → ℝ} {k K : ℝ≥0} (hk : k < 1) (hr : LipschitzWith k r)
    (ke : (K:ℝ) = 2/(1-k)) :
    let f := fun u => (u + r u)/2
    StrictMono f ∧ LipschitzWith 1 f ∧ AntilipschitzWith K f := by
  intro f
  have h : (k : ℝ) < 1 := by exact_mod_cast hk
  have bd (x y : ℝ) (e : y ≤ x) :
      (1-k)*(x-y) ≤ 2*(f x-f y) ∧ f x-f y ≤ x-y := by
    have m := hr.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e),abs_le] at m
    unfold f
    constructor <;> nlinarith
  have mono : StrictMono f := fun x y hxy => by
    linarith [(bd y x hxy.le).1,mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]
  have one (x y : ℝ) (e : y ≤ x) :
      dist (f x) (f y) ≤ dist x y ∧ dist x y ≤ (K:ℝ)*dist (f x) (f y) := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e),
      abs_of_nonneg (sub_nonneg.mpr (mono.monotone e)),ke,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h)]
    exact ⟨(bd x y e).2,by rw [mul_comm (x-y)]; exact (bd x y e).1⟩
  have both (x y : ℝ) :
      dist (f x) (f y) ≤ dist x y ∧ dist x y ≤ (K:ℝ)*dist (f x) (f y) := by
    rcases le_total y x with e|e
    · exact one x y e
    rw [dist_comm x y,dist_comm (f x)]
    exact one y x e
  exact ⟨mono,LipschitzWith.of_dist_le_mul fun x y => by simpa using (both x y).1,
    AntilipschitzWith.of_le_mul_dist fun x y => (both x y).2⟩

end PlasmaLean.Circular.CoilControl
