/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidGap

/-! # Angular variance of the corrected height -/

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

theorem bracket (m : Mask k) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (t : ℝ) (s : Phase) :
    Jet.bracket (frequency y i) (test m ℓ i t y) (test m ℓ i t y) s =
      frequency y i s * weight i t s.2.2 ^ 2 *
        (‖s.2.2‖^2 * ‖vector m ℓ s.2.1‖^2 - ⟪s.2.2,vector m ℓ s.2.1⟫^2) := by
  rw [← angular_square]
  simp [Jet.bracket,test,Jet.product,scalar,moment,radial_value,radial_rot,Fin.sum_univ_three]
  ring

theorem variance_cap (i : Fin 4) (q : 0 < t) (p : Space) :
    t / ‖p‖ ^ 3 * weight i t p ^ 2 * ‖p‖ ^ 2 ≤ SI.light^2 * ‖p‖^3 / t := by
  by_cases z : ‖p‖ = 0
  · simp [z]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (weight_nonneg i q p) (weight_le i q p) 2)
    (by positivity : 0 ≤ t / ‖p‖^3)) (sq_nonneg ‖p‖)).trans_eq (by field_simp)

theorem noise_cap (b : Bounds m C) (u : Band k i C P ℓ t r)
    (a : ℓ⁻¹ • s.2.1 ∈ k.Ω) (p : ‖s.2.2‖ ≤ P)
    (e : frequency y i s = t / ‖s.2.2‖^3) :
    Jet.bracket (frequency y i) (test m ℓ i t y) (test m ℓ i t y) s ∈ Icc 0 (r^2/32) := by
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
  unfold noise
  calc
    _ = SI.light^2 * ‖s.2.2‖^3 * C^2 / (t * ℓ^2) := by ring
    _ ≤ _ := by gcongr

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
