/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPeriod

/-! # Selecting a period zero by separate slopes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

def diagonalPoint (p : ℝ × ℝ) : ℝ × ℝ := ((p.1-p.2)/2,(p.1+p.2)/2)

theorem diagonal_dist (p q : ℝ × ℝ) :
    dist p q = |(diagonalPoint p).1-(diagonalPoint q).1| +
      |(diagonalPoint p).2-(diagonalPoint q).2| := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  dsimp [diagonalPoint]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

def SlopeBand (k : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, y ≤ x → (1-k)*(x-y) ≤ f x-f y ∧ f x-f y ≤ (1+k)*(x-y)

theorem SlopeBand.remainder {k : ℝ} {f : ℝ → ℝ} {s : Set ℝ} (h : SlopeBand k f s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : |f x-f y-(x-y)| ≤ k*|x-y| := by
  rcases le_total y x with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e),abs_le]
    constructor <;> linarith [h x hx y hy e]
  rw [abs_of_nonpos (sub_nonpos.mpr e),abs_le]
  constructor <;> linarith [h y hy x hx e]

theorem diagonal_lip {s t : Set ℝ} {B : ℝ × ℝ → ℝ} {k : ℝ≥0}
    (row : ∀ y ∈ t, SlopeBand k (fun x => -B (x,y)) s)
    (col : ∀ x ∈ s, SlopeBand k (fun y => B (x,y)) t) :
    LipschitzOnWith k (fun p => p.2 - B (diagonalPoint p)) (diagonalPoint ⁻¹' (s ×ˢ t)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [Real.dist_eq,diagonal_dist,mul_add]
  let x := (diagonalPoint p).1
  let y := (diagonalPoint p).2
  let z := (diagonalPoint q).1
  let w := (diagonalPoint q).2
  have h := (row y hp.2).remainder hp.1 hq.1
  have e := (col z hq.1).remainder hp.2 hq.2
  have a : y-x = p.2 := by dsimp [y,x,diagonalPoint]; ring
  have b : w-z = q.2 := by dsimp [w,z,diagonalPoint]; ring
  change |-B (x,y) - -B (z,y) - (x-z)| ≤ k.val * |x-z| at h
  change |B (z,y)-B (z,w)-(y-w)| ≤ k.val * |y-w| at e
  change |p.2-B (x,y)-(q.2-B (z,w))| ≤ k.val*|x-z| + k.val*|y-w|
  rw [abs_le] at h e ⊢
  constructor <;> linarith

end PlasmaLean.Circular.CoilControl
