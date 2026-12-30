/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactEnds

/-! # Directional passages on refinements of laboratory time -/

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

/-- Directional variation on a fixed uniform grid, with the sign +1
for exits from a region whose indicator is sampled. -/
def changes (σ : ℝ) (a : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (10*(n+1)),
    max (σ * (a (instant (tick n j)) - a (instant (tick n (j+1))))) 0

/-- Phase test evaluated at the right endpoint of each change. -/
def tested (σ : ℝ) (a f : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (10*(n+1)),
    σ * (a (instant (tick n j)) - a (instant (tick n (j+1)))) * f (instant (tick n (j+1)))

/-- The corresponding predictable sum against increments of the test. -/
def predict (a f : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (10*(n+1)),
    a (instant (tick n j)) * (f (instant (tick n (j+1))) - f (instant (tick n j)))

theorem test_bound (σ : ℝ) (a f : ℝ → ℝ) (n : ℕ)
    (k : ∀ t ∈ I, f t ∈ Icc (0:ℝ) 1) : tested σ a f n ≤ changes σ a n := by
  apply Finset.sum_le_sum
  intro j _
  have h := k _ (tick n (j+1)).property
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) h.1).trans
    (mul_le_of_le_one_right (le_max_right _ _) h.2)

theorem by_parts (σ : ℝ) (a f : ℝ → ℝ) (n : ℕ) :
    tested σ a f n = σ * (a 0 * f 0 - a 10 * f 10 + predict a f n) := by
  let w j := a (instant (tick n j)) * f (instant (tick n j))
  have e : a 0 * f 0 - a 10 * f 10 =
      ∑ j ∈ Finset.range (10*(n+1)), (w j - w (j+1)) := by
    rw [Finset.sum_range_sub' w]
    simp only [w,tick_start,tick_end]
  rw [e,predict,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [w]
  ring

def side (A : Set Space) (z : Book) (t : ℝ) :=
  A.indicator (fun _ => (1:ℝ)) (particlePosition z t)

/-- Supremum of counts of one orientation, observing the frozen endpoints
as well as all states in the active lifetime. -/
def passages (A : Set Space) (σ : ℝ) (z : Book) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (changes σ (side A z) n)

theorem side_meas {A : Set Space} (m : MeasurableSet A) (t : ℝ) :
    Measurable (fun z => side A z t) :=
  (measurable_const.indicator m).comp (recovered_meas.comp measurable_prodMk_right).snd.fst

theorem measurable {A : Set Space} (m : MeasurableSet A) (σ : ℝ) :
    Measurable (passages A σ) := by
  apply Measurable.iSup
  intro n
  apply Measurable.ennreal_ofReal
  exact Finset.measurable_sum _ (fun _ _ =>
    (measurable_const.mul ((side_meas m _).sub (side_meas m _))).max measurable_const)

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
