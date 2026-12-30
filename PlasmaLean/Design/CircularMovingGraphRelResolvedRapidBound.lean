/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidWeight

/-! # Relativistic speeds and a smooth radial multiplier -/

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

theorem mass_le {a : ℝ} (q : 0 < a) (p : Space) : a ≤ Capped.shellEnergy a p := by
  unfold Capped.shellEnergy
  exact (Real.sqrt_sq q.le).symm.le.trans (Real.sqrt_le_sqrt (by simp))

theorem norm_le_energy (a : ℝ) (p : Space) : ‖p‖ ≤ Capped.shellEnergy a p := by
  unfold Capped.shellEnergy
  exact (Real.sqrt_sq (norm_nonneg p)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))

theorem energy_le {a : ℝ} (q : 0 < a) (p : Space) : Capped.shellEnergy a p ≤ ‖p‖ + a :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg p]⟩

theorem speed_cap (i : Fin 4) (p : Space) : ‖SI.speed i p‖ ≤ SI.light := by
  have e := energy_pos (SI.rest_pos i) p
  rw [SI.speed,Capped.speedField,norm_smul,norm_smul,Real.norm_of_nonneg light_pos.le,
    Real.norm_of_nonneg (inv_nonneg.mpr e.le)]
  simpa using mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ e).mpr
    (show ‖p‖ ≤ Capped.shellEnergy (SI.rest i) p * 1 from by simpa using norm_le_energy _ p))
      light_pos.le

theorem weight_nonneg (i : Fin 4) (q : 0 < t) (p : Space) : 0 ≤ weight i t p := by
  unfold weight
  have := energy_pos (SI.rest_pos i) p
  have := energy_pos (inv_pos.mpr q) p
  have := light_pos
  positivity

theorem weight_le (i : Fin 4) (q : 0 < t) (p : Space) :
    weight i t p ≤ SI.light * ‖p‖^2 / t := by
  have a := energy_pos (SI.rest_pos i) p
  have c := energy_pos (inv_pos.mpr q) p
  have := light_pos
  have e : ‖p‖^2 ≤ Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p := by
    rw [sq]
    exact mul_le_mul (norm_le_energy _ _) (norm_le_energy _ _) (norm_nonneg p) a.le
  unfold weight
  rw [div_le_div_iff₀ (by positivity) q]
  nlinarith only [mul_le_mul_of_nonneg_left e (by positivity :
    0 ≤ SI.light * ‖p‖^2 * t),show 0 ≤ SI.light * ‖p‖^2 * t *
      (Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p) by positivity]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
