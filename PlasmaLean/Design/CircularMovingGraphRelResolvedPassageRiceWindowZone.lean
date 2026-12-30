/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowWave
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageProbe

/-! # A drift estimate on the protected velocity support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid
namespace IntervalTest
variable {Δ : ℝ}
theorem Scale.protected_value (q : Scale t Δ) (b : Rapid.Bounds m C) (c : Smooth k) (f : Aligned k y ℓ)
    (l : 1 ≤ ℓ) (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) (p : ‖s.2.2‖ ≤ V)
    (e : frequency y i s = t / ‖s.2.2‖^3) :
    let u := Passage.wave y i (height m ℓ) (frequencyAt ℓ t Δ) (Rapid.test m ℓ i t y)
    |u.1 s| ≤ 1 + Rapid.displacement C V ∧
    |u.2.1 s| ≤ (movePrice C V i + Rapid.displacement C V * (SI.light*C))/Δ := by
  have n := one_pos.trans_le l
  have e₁ := q.strength
  have g := k.strip_subset (half_lt_self k.positive) j
  have h := travel_estimate (y:=y) (i:=i) b n (one_pos.trans_le e₁) g p
  have := light_pos
  have := b.positive
  have := (norm_nonneg _).trans p
  refine q.wave (smooth_height _ c ℓ) n (by unfold Rapid.displacement; positivity)
    h (moving_estimate b c f l j p e (max_eq_right e₁).symm (zero_le_one.trans e₁)) ?_
  rw [gradient_pair m c]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (speed_cap _ _)
    (b.vector_cap n g) (norm_nonneg _) light_pos.le)).trans_eq (by ring)
theorem Scale.gate (q : Scale t Δ) (e : χ s.2.1 ∈ Icc (0:ℝ) 1)
    (j : |fderiv ℝ χ s.2.1 (SI.speed i s.2.2)| ≤ M)
    (b : |u.1 s| ≤ L) (d : |u.2.1 s| ≤ C/Δ) :
    |(Passage.gate y i χ u).1 s| ≤ max L (C + L*M) ∧
    |(Passage.gate y i χ u).2.1 s| ≤ max L (C + L*M)/Δ := by
  have v : |χ s.2.1| ≤ 1 := (abs_of_nonneg e.1).trans_le e.2
  constructor
  · change |χ s.2.1 * u.1 s| ≤ _
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) v).trans b).trans (le_max_left _ _)
  rw [gate_drift]
  refine (abs_add_le _ _).trans (le_trans ?_
    (div_le_div_of_nonneg_right (le_max_right _ _) q.pos.le))
  rw [add_div]
  apply add_le_add
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) v).trans d
  rw [flow,abs_mul]
  have h := mul_le_mul b j (abs_nonneg _) ((abs_nonneg _).trans b)
  exact h.trans (q.expand ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h))

end IntervalTest
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
