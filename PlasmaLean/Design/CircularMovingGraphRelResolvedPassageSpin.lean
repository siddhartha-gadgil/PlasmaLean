/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageTarget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidError

/-! # Clipping the angular correction rate below at one -/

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

/-- The first harmonic correction uses t at least one even for the
collisionless limit. When the actual rate is below one the uncancelled
velocity contributes a bounded term. -/
theorem remainder (i : Fin 4) (p : Space) {α : ℝ} (e : t = max 1 α) (j : 0 ≤ α) :
    ‖SI.speed i p - (2*(α/‖p‖^3)*Rapid.weight i t p) • p‖ ≤
      (SI.light + SI.light / SI.rest i) / t := by
  obtain rfl := e
  have m := SI.rest_pos i
  have l := light_pos
  rcases le_total 1 α with v|v
  · rw [max_eq_right v]
    exact (Rapid.residual i (one_pos.trans_le v) p).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left l.le) j)
  rw [max_eq_left v,div_one]
  have r := Rapid.residual i one_pos p
  rw [div_one] at r
  have h : SI.speed i p - (2*(α/‖p‖^3)*Rapid.weight i 1 p) • p =
      (1-α) • SI.speed i p +
        α • (SI.speed i p - (2*(1/‖p‖^3)*Rapid.weight i 1 p) • p) := by
    rw [smul_sub,smul_smul,show α*(2*(1/‖p‖^3)*Rapid.weight i 1 p) =
      2*(α/‖p‖^3)*Rapid.weight i 1 p by ring,sub_smul,one_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr v)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ j)).trans (speed_cap _ _)
  rw [norm_smul,Real.norm_of_nonneg j]
  exact (mul_le_of_le_one_left (norm_nonneg _) v).trans r

def movePrice (C V : ℝ) (i : Fin 4) := SI.light * C + Rapid.streaming C V i

theorem moving_estimate (b : Rapid.Bounds m C) (c : Smooth k) (f : Aligned k y ℓ)
    (l : 1 ≤ ℓ) (j : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) (p : ‖s.2.2‖ ≤ V)
    {α : ℝ} (e : frequency y i s = α / ‖s.2.2‖^3) (w : t = max 1 α) (z : 0 ≤ α) :
    |(Rapid.test m ℓ i t y).2.1 s| ≤ movePrice C V i / (t*ℓ) := by
  have q : 0 < t := w.symm ▸ one_pos.trans_le (le_max_left _ _)
  have n : 0 < ℓ := one_pos.trans_le l
  have g := k.strip_subset (half_lt_self k.positive) j
  have := SI.rest_pos i
  have := light_pos
  have := b.positive
  have := (norm_nonneg _).trans p
  rw [test_drift m c q (f _ _ g).1,e]
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (remainder i s.2.2 w z) (b.vector_cap n g) (norm_nonneg _) (by positivity))
  have h₂ : |Rapid.weight i t s.2.2| ≤ SI.light * V^2 / t := by
    rw [abs_of_nonneg (weight_nonneg i q _)]
    exact (weight_le i q _).trans (by gcongr)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ (mul_le_mul h₂ (inner_stream b c f i l j p)
    (abs_nonneg _) (by positivity))).trans_eq (by unfold movePrice Rapid.streaming; ring)

theorem travel_estimate (b : Rapid.Bounds m C) (n : 0 < ℓ) (q : 0 < t)
    (j : ℓ⁻¹ • s.2.1 ∈ k.Ω) (p : ‖s.2.2‖ ≤ V) :
    |(Rapid.test m ℓ i t y).1 s - height m ℓ s.2.1| ≤ Rapid.displacement C V / (t*ℓ) := by
  have := b.positive
  have := light_pos
  rw [value,add_sub_cancel_left,abs_mul,abs_of_nonneg (weight_nonneg i q _)]
  refine (mul_le_mul (weight_le i q _)
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (b.vector_cap n j) (norm_nonneg _)))
    (abs_nonneg _) (by positivity)).trans ?_
  unfold Rapid.displacement
  calc
    _ = SI.light * ‖s.2.2‖^3 * C / (t * ℓ) := by ring
    _ ≤ _ := by gcongr

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
