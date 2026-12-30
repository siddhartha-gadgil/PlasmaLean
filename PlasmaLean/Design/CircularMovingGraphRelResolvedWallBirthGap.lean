/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthScale

/-! # Nested cutoffs and disjoint compact zones for the derivative costs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


def innerCut (K : Set Space) (d : ℝ) := barrierAt K (d/8) (2*(d/8))
def outerCut (K : Set Space) (d : ℝ) := barrierAt K (d/8) (11*(d/8)/2)
def innerStrip (K : Set Space) (d : ℝ) := strip K (d/8) (2*(d/8))
def outerStrip (K : Set Space) (d : ℝ) := strip K (d/8) (11*(d/8)/2)

def firstPrice := 8*kernel₁
def secondPrice := 64*kernel₂
def gapPrice (d : ℝ) := max (firstPrice/d) (secondPrice/d^2)

variable {d : ℝ}

theorem price_eq (d : ℝ) : gapPrice d = derivativeCost (d/8) := by
  unfold gapPrice derivativeCost firstPrice secondPrice
  congr 1 <;> simp only [div_eq_mul_inv,mul_inv,inv_inv] <;> ring

theorem inner_one (p : 0 < d) (x : Space) (h : x ∈ tsupport (outerCut K d)) :
    innerCut K d =ᶠ[𝓝 x] 1 := by
  have a : 0 < d/8 := by positivity
  apply barrierAt_one a
  intro b
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  apply barrierAt_zero a
  exact thickening_mono (by linarith only [p]) _ b

theorem outer_one (p : 0 < d) (m : ∀ x ∈ U, ∀ y ∈ K, d ≤ dist x y)
    (x : Space) (h : x ∈ U) :
    outerCut K d =ᶠ[𝓝 x] 1 := by
  apply barrierAt_one (by positivity)
  intro b
  obtain ⟨y,j,k⟩ := mem_thickening_iff.mp b
  linarith only [m x h y j,p,k]

theorem gap_barriers (k : IsCompact K) (p : 0 < d)
    (m : ∀ x ∈ U, ∀ y ∈ K, d ≤ dist x y) :
    Barrier K (innerCut K d) (gapPrice d) ∧ Barrier K (outerCut K d) (gapPrice d) ∧
      (∀ x ∈ U, outerCut K d =ᶠ[𝓝 x] 1) ∧
      (∀ x ∈ tsupport (outerCut K d), innerCut K d =ᶠ[𝓝 x] 1) := by
  rw [price_eq]
  exact ⟨barrierAt_spec k (by positivity) (by linarith only [p]),
    barrierAt_spec k (by positivity) (by linarith only [p]),outer_one p m,inner_one p⟩

theorem compact_strips (k : IsCompact K) (d : ℝ) :
    IsCompact (innerStrip K d) ∧ IsCompact (outerStrip K d) :=
  ⟨strip_compact k _ _,strip_compact k _ _⟩

theorem strips_disjoint (K : Set Space) (p : 0 < d) :
    Disjoint (innerStrip K d) (outerStrip K d) := by
  apply Set.disjoint_left.mpr
  intro x a b
  exact b.2 (cthickening_subset_thickening' (by linarith only [p])
    (by linarith only [p]) _ a.1)

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
