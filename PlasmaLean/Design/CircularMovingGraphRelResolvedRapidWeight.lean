/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTarget

/-! # Smooth inverse angular damping near zero momentum -/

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

/-- The second mass regularizes the reciprocal collision rate. -/
def weight (i : Fin 4) (t : ℝ) (p : Space) :=
  SI.light * (‖p‖^2)^2 /
    (2*t * Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p)

theorem energy_pos {a : ℝ} (j : 0 < a) (p : Space) : 0 < Capped.shellEnergy a p := by
  unfold Capped.shellEnergy
  positivity

theorem radial (i : Fin 4) (t : ℝ) (p q : Space)
    (a : ‖p‖^2 = ‖q‖^2) : weight i t p = weight i t q := by
  unfold weight Capped.shellEnergy
  rw [a]

theorem smooth (i : Fin 4) (q : 0 < t) : ContDiff ℝ ∞ (weight i t) := by
  have d : ContDiff ℝ ∞ (fun p : Space => ‖p‖^2) := contDiff_id.norm_sq ℝ
  exact (contDiff_const.mul (d.pow 2)).div
    ((contDiff_const.mul (Capped.shell_smooth (SI.rest_pos i))).mul
      (Capped.shell_smooth (inv_pos.mpr q))) fun p =>
    ne_of_gt (mul_pos (mul_pos (by positivity) (energy_pos (SI.rest_pos i) p))
      (energy_pos (inv_pos.mpr q) p))

theorem perpendicular {f : Space → ℝ} (g : Differentiable ℝ f)
    (m : ∀ p q : Space, ‖p‖^2 = ‖q‖^2 → f p = f q)
    (p v : Space) (d : ⟪p,v⟫ = 0) : fderiv ℝ f p v = 0 := by
  let φ := fun a : ℝ => f (p + a • v)
  have a : HasDerivAt φ (fderiv ℝ f p v) 0 := by
    have h := (g (p + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
    simpa [Function.comp_def,φ] using h
  have b : (fun x => φ (-x)) = φ := by
    ext x
    apply m
    simp [norm_add_sq_real,real_inner_smul_right,d]
  have a' : HasDerivAt φ (fderiv ℝ f p v) (-(0:ℝ)) := by simpa using a
  have c := a'.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have h : HasDerivAt (fun x => φ (-x)) (-fderiv ℝ f p v) 0 := by
    simpa [Function.comp_def] using c
  rw [b] at h
  linarith [h.unique a]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
