/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTranslate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticBracket

/-! # Angular damping and rotation on the transverse plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

/-- b carries the sign of the charge. The denominator contains the
squares of both rates. No inequality between them is required. -/
def response (d : ℝ) (b n : Space) : Space :=
  (d ^ 2 + ‖b‖ ^ 2)⁻¹ • (d • n + cross b n)

theorem perpendicular (b n : Space) : ⟪n, cross b n⟫ = 0 := by
  simp only [cross, crossProduct, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp
  ring

theorem area (b n : Space) :
    ‖cross b n‖ ^ 2 = ‖b‖ ^ 2 * ‖n‖ ^ 2 - ⟪b, n⟫ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, cross, crossProduct, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp
  ring

theorem cycle (u b n : Space) :
    ⟪cross u b, n⟫ = ⟪u, cross b n⟫ := by
  simp only [cross, crossProduct, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp
  ring

theorem double (b n : Space) :
    cross b (cross b n) = ⟪b, n⟫ • b - ‖b‖ ^ 2 • n := by
  rw [← real_inner_self_eq_norm_sq]
  ext j
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [cross, crossProduct] <;> ring

theorem response_size (d : ℝ) (b n : Space) :
    ‖response d b n‖ ^ 2 =
      ((d ^ 2 + ‖b‖ ^ 2) * ‖n‖ ^ 2 - ⟪b, n⟫ ^ 2) / (d ^ 2 + ‖b‖ ^ 2) ^ 2 := by
  rw [response, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real,
    real_inner_smul_left, perpendicular, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, area, inv_pow, div_eq_mul_inv]
  ring

theorem response_normal (p : 0 < d ^ 2 + ‖b‖ ^ 2) (e : ⟪b, n⟫ = 0) :
    ‖response d b n‖ ^ 2 = ‖n‖ ^ 2 / (d ^ 2 + ‖b‖ ^ 2) := by
  rw [response_size, e]
  field_simp
  ring

theorem balance (p : 0 < d ^ 2 + ‖b‖ ^ 2) (n : Space) :
    n + cross b (response d b n) - d • response d b n =
      (⟪b, n⟫ / (d ^ 2 + ‖b‖ ^ 2)) • b := by
  simp only [response, ← crossBilinear_apply, map_smul, map_add]
  simp only [crossBilinear_apply, double]
  have c : (d ^ 2+‖b‖ ^ 2) * (d ^ 2+‖b‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ p.ne'
  nth_rw 1 [← one_smul ℝ n, ← c]
  rw [div_eq_mul_inv]
  module

theorem cancel (p : 0 < d ^ 2 + ‖b‖ ^ 2) (e : ⟪b, n⟫ = 0) :
    n + cross b (response d b n) - d • response d b n = 0 := by
  rw [balance p, e, zero_div, zero_smul]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
