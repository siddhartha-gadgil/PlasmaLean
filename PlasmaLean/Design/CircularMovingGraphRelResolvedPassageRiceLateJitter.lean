/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateWidth

/-! # Drift and angular variation over one interval -/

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
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ : ℝ}

theorem drift (b : Bounds m C) (u : Width k i C P ℓ t r Δ)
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
  have h₂ : |Rapid.weight i t s.2.2| ≤ SI.light * P^2 / t := by
    rw [abs_of_nonneg (weight_nonneg i q _)]
    exact (weight_le i q _).trans (by gcongr)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact ((add_le_add h₁ (mul_le_mul h₂ (inner_stream b c a i u.length j p)
    (abs_nonneg _) (by positivity))).trans_eq
    (show _ = streaming C P i / (t*ℓ) by unfold Rapid.streaming; ring)).trans u.slope

theorem jitter (b : Bounds m C) (u : Width k i C P ℓ t r Δ)
    (a : ℓ⁻¹ • s.2.1 ∈ k.Ω) (p : ‖s.2.2‖ ≤ P)
    (e : frequency y i s = t / ‖s.2.2‖^3) :
    Jet.bracket (frequency y i) (test m ℓ i t y) (test m ℓ i t y) s ∈ Icc 0 (r^2/(32*Δ)) := by
  have l : 0 < ℓ := one_pos.trans_le u.length
  have q : 0 < t := one_pos.trans_le u.rate
  have w : 0 ≤ frequency y i s := by rw [e]; positivity
  constructor
  · exact mul_nonneg w (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [bracket,e]
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)).trans
  rw [← mul_assoc]
  refine (mul_le_mul (variance_cap i q _) (pow_le_pow_left₀ (norm_nonneg _)
    (b.vector_cap l a) 2) (sq_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ u.jitter
  unfold Rapid.noise
  calc
    _ = SI.light^2 * ‖s.2.2‖^3 * C^2 / (t * ℓ^2) := by ring
    _ ≤ _ := by gcongr

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
