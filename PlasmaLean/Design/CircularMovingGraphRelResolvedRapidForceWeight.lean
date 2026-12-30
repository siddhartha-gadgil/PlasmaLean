/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceProduct
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidBound

/-! # Pointwise force bound for the smooth radial jet -/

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

def logarithm (i : Fin 4) (t : ℝ) (p : Space) :=
  4 - ‖p‖^2 / Capped.shellEnergy (SI.rest i) p ^ 2 - ‖p‖^2 / Capped.shellEnergy t⁻¹ p ^ 2

theorem differential (i : Fin 4) (q : 0 < t) (p v : Space) :
    fderiv ℝ (weight i t) p v =
      SI.light / (2*t) *
        (‖p‖^2 / (Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p)) *
        logarithm i t p * ⟪p,v⟫ := by
  have a := energy_pos (SI.rest_pos i) p
  have b := energy_pos (inv_pos.mpr q) p
  have z := energy_pos (show 0 < 1/t by positivity) p
  have g := product_derivative i q p v
  dsimp only at g
  apply mul_left_cancel₀ (mul_pos a b).ne'
  rw [eq_sub_of_add_eq g]
  unfold weight logarithm
  field_simp
  ring

theorem log_bound (i : Fin 4) (q : 0 < t) (p : Space) :
    |logarithm i t p| ≤ 4 := by
  have g (a : ℝ) (m : 0 < a) : ‖p‖^2 / Capped.shellEnergy a p ^ 2 ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_one (sq_pos_of_pos (energy_pos m p))).mpr ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_energy _ p) 2
  obtain ⟨l,r⟩ := g _ (SI.rest_pos i)
  obtain ⟨s,v⟩ := g _ (inv_pos.mpr q)
  unfold logarithm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem derivative_bound (i : Fin 4) (q : 0 < t) (p v : Space) :
    |fderiv ℝ (weight i t) p v| ≤ 2 * SI.light * ‖p‖ * ‖v‖ / t := by
  have l := energy_pos (SI.rest_pos i) p
  have d := energy_pos (inv_pos.mpr q) p
  have h : ‖p‖^2 / (Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p) ≤ 1 := by
    rw [div_le_one (mul_pos l d),sq]
    exact mul_le_mul (norm_le_energy _ _) (norm_le_energy _ _) (norm_nonneg p) l.le
  have := light_pos
  rw [differential i q,abs_mul,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ SI.light / (2*t) *
      (‖p‖^2 / (Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p)))]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ SI.light / (2*t))) (log_bound i q p) (abs_nonneg _)
    (by positivity)) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
