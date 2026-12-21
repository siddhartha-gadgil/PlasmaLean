/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Continuing the zero of a period equation through frequency gaps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

private theorem root_bounds {x y : ℝ} (hx : 0 ≤ x)
    (h : |x-y| ≤ 1/2 * max |x| |y|) : x ≤ 2*y ∧ y ≤ 2*x := by
  rw [abs_of_nonneg hx] at h
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    rcases le_total x y with e | e
    · rw [max_eq_right e,abs_le] at h
      constructor <;> linarith
    · rw [max_eq_left e,abs_le] at h
      constructor <;> linarith
  · rw [abs_of_nonpos hy] at h
    rcases le_total x (-y) with e | e
    · rw [max_eq_right e,abs_le] at h
      constructor <;> linarith
    · rw [max_eq_left e,abs_le] at h
      constructor <;> linarith

/-- Extend just the remainder. The resulting global graph gives the exact
zero criterion on the original (possibly disconnected) set. -/
theorem root_graph {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (mem : (a,b) ∈ s) (zero : f (a,b) = 0)
    (lip : LipschitzOnWith (1/2) (fun p : ℝ × ℝ => f p - (p.2 - p.1)) s) :
    ∃ g : ℝ → ℝ, g a = b ∧ LipschitzWith 2 g ∧ AntilipschitzWith 2 g ∧ StrictMono g ∧
      ∀ x y, (x,y) ∈ s → (f (x,y) = 0 ↔ g x = y) := by
  obtain ⟨r,hr,eq⟩ := lip.extend_real
  let F := fun x y : ℝ => x - r (x,y)
  have c (x : ℝ) : ContractingWith (1/2) (F x) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    have e : dist (F x y) (F x z) = dist (r (x,y)) (r (x,z)) := by
      rw [dist_comm (F x y),Real.dist_eq,Real.dist_eq]
      exact congrArg abs (show x-r (x,z)-(x-r (x,y)) = r (x,y)-r (x,z) by linarith)
    rw [e]
    simpa [Prod.dist_eq,dist_nonneg] using hr.dist_le_mul (x,y) (x,z)
  let g := fun x => ContractingWith.fixedPoint (F x) (c x)
  have fixed (x) : x - r (x,g x) = g x := (c x).fixedPoint_isFixedPt
  have iff (x y) (h : (x,y) ∈ s) : f (x,y) = 0 ↔ g x = y := by
    have e : f (x,y) - (y-x) = r (x,y) := eq h
    constructor
    · intro z
      exact ((c x).fixedPoint_unique (x := y) (show x - r (x,y) = y by linarith)).symm
    · intro z
      have u := fixed x
      rw [z] at u
      linarith
  have slope (x y : ℝ) (h : y ≤ x) : x-y ≤ 2*(g x-g y) ∧ g x-g y ≤ 2*(x-y) := by
    apply root_bounds (sub_nonneg.mpr h)
    rw [show x-y-(g x-g y) = r (x,g x) - r (y,g y) by linarith [fixed x,fixed y]]
    simpa [Prod.dist_eq,Real.dist_eq] using hr.dist_le_mul (x,g x) (y,g y)
  have mono : StrictMono g := fun x y h => by linarith [(slope y x h.le).1]
  have d (x y : ℝ) (h : y ≤ x) :
      dist x y ≤ 2 * dist (g x) (g y) ∧ dist (g x) (g y) ≤ 2 * dist x y := by
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (mono.monotone h))] using slope x y h
  have both (x y : ℝ) :
      dist x y ≤ 2 * dist (g x) (g y) ∧ dist (g x) (g y) ≤ 2 * dist x y := by
    rcases le_total y x with h | h
    · exact d x y h
    · rw [dist_comm x y,dist_comm (g x) (g y)]
      exact d y x h
  exact ⟨g,(iff _ _ mem).mp zero,LipschitzWith.of_dist_le_mul fun x y => by
    simpa using (both x y).2,AntilipschitzWith.of_le_mul_dist fun x y => by
    simpa using (both x y).1,mono,iff⟩

end PlasmaLean.Circular.CoilControl
