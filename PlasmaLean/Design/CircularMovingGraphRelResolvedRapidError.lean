/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidDrift
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidGap

/-! # A uniform streaming error for the corrected height -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

theorem drift_cap (b : Bounds m C) (u : Band k i C P ℓ t r)
    (c : Smooth k) (a : Aligned k y ℓ)
    (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) (p : ‖s.2.2‖ ≤ P)
    (e : frequency y i s = t / ‖s.2.2‖^3) :
    |(test m ℓ i t y).2.1 s| ≤ r/10 := by
  have q : 0 < t := one_pos.trans_le u.rate
  have l : 0 < ℓ := one_pos.trans_le u.length
  have g := k.strip_subset (half_lt_self k.positive) j
  have h := (a s.1 _ g).1
  have := SI.rest_pos i
  have := light_pos
  rw [test_drift m c q h,e]
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (residual i q s.2.2) (b.vector_cap l g) (norm_nonneg _) (by positivity))
  have h₂ : |weight i t s.2.2| ≤ SI.light * P^2 / t := by
    rw [abs_of_nonneg (weight_nonneg i q _)]
    exact (weight_le i q _).trans (by gcongr)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact ((add_le_add h₁ (mul_le_mul h₂ (inner_stream b c a i u.length j p)
    (abs_nonneg _) (by positivity))).trans_eq
    (show _ = streaming C P i / (t*ℓ) by unfold streaming; ring)).trans u.slope

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
