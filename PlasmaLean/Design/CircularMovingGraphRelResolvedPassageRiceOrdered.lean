/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceGrid

/-! # Directional variation increases under refinement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

/-- Variation of the chosen sign in a real sequence, up to index n. -/
def partialSum (σ : ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, max (σ*(v j - v (j+1))) 0

theorem sum_mono (σ : ℝ) (v : ℕ → ℝ) : Monotone (partialSum σ v) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [partialSum,partialSum,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_right _ _)

theorem edge (σ : ℝ) (v : ℕ → ℝ) {j k : ℕ} (p : j ≤ k) :
    max (σ*(v j - v k)) 0 ≤ partialSum σ v k - partialSum σ v j := by
  refine max_le ?_ (sub_nonneg.mpr (sum_mono σ v p))
  induction k, p using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [show partialSum σ v (k+1) = partialSum σ v k + max (σ*(v k - v (k+1))) 0
      by simp [partialSum,Finset.sum_range_succ]]
    linarith [le_max_left (σ*(v k - v (k+1))) 0]

theorem refinement (σ : ℝ) (v : ℕ → ℝ) {N M : ℕ} {w : ℕ → ℕ}
    (o : ∀ j < N, w j ≤ w (j+1)) (h : w N ≤ M) :
    partialSum σ (fun j => v (w j)) N ≤ partialSum σ v M := by
  have e := Finset.sum_le_sum
    (s:=Finset.range N) (fun j m => edge σ v (o j (Finset.mem_range.mp m)))
  rw [Finset.sum_range_sub (fun n => partialSum σ v (w n))] at e
  refine e.trans ((sub_le_self _ ?_).trans (sum_mono σ v h))
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
