/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidBound

/-! # The unmatched streaming velocity at the regularized origin -/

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

theorem ratio_error {a r s : ℝ} (q : 0 < a) (m : a ≤ s)
    (h : r ≤ s) (c : s ≤ r + a) : (1-r/s)*r ≤ a := by
  have p : 0 < s := q.trans_le m
  have j : 0 ≤ 1-r/s := sub_nonneg.mpr ((div_le_one p).mpr h)
  exact (mul_le_mul_of_nonneg_left h j).trans (by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ p.ne']
    linarith)

theorem factor (i : Fin 4) (q : 0 < t) (p : Space) :
    2*(t/‖p‖^3) * weight i t p =
      SI.light * (Capped.shellEnergy (SI.rest i) p)⁻¹ *
      (‖p‖ / Capped.shellEnergy t⁻¹ p) := by
  unfold weight
  by_cases j : ‖p‖ = 0
  · simp [j]
  have l := energy_pos (SI.rest_pos i) p
  have b := energy_pos (inv_pos.mpr q) p
  field_simp

theorem residual (i : Fin 4) (q : 0 < t) (p : Space) :
    ‖SI.speed i p - (2*(t/‖p‖^3) * weight i t p) • p‖ ≤ SI.light / SI.rest i / t := by
  let S := Capped.shellEnergy t⁻¹ p
  have ps : 0 < S := energy_pos (inv_pos.mpr q) p
  have m := SI.rest_pos i
  have h := energy_pos m p
  have d := norm_le_energy t⁻¹ p
  have j : 0 ≤ 1-‖p‖/S := sub_nonneg.mpr ((div_le_one ps).mpr d)
  have := light_pos
  rw [SI.speed,Capped.speedField,smul_smul,factor i q,← sub_smul,
    ← mul_one_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [mul_assoc,← div_eq_mul_inv]
  exact (mul_le_mul (div_le_div_of_nonneg_left light_pos.le m (mass_le m p))
    (ratio_error (inv_pos.mpr q) (mass_le (inv_pos.mpr q) p)
      d (energy_le (inv_pos.mpr q) p))
    (mul_nonneg j (norm_nonneg p)) (by positivity)).trans_eq (div_eq_mul_inv _ _).symm

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
