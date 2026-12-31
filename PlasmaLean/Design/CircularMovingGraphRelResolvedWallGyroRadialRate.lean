/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialSmooth

/-! # Differentiating the smoothed ratio without dividing by momentum -/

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

variable {W : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α k : ℝ} {p j : Space} {z : Kinetic.State}

/-- Shell-energy variation along an arbitrary momentum increment. -/
theorem shell_rate (a : 0 < m) (p j : Space) :
    fderiv ℝ (Collision.H m) p j = (Collision.H m p)⁻¹ * ⟪p, j⟫ := by
  change fderiv ℝ (Capped.shellEnergy m) p j = _
  rw [Kinetic.shell_derivative a, Capped.speedField, real_inner_smul_left]
  rfl

/-- Clear the two shell energies, both positive at the origin. -/
theorem ratio_cleared (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    (fun p => ratio i α r k p * (Collision.H (SI.rest i) p * Collision.H r p)) =
      fun p => (k * SI.light / (2 * α)) * (‖p‖ ^ 2) ^ 2 := by
  funext p
  have u := H_pos h p
  have v := H_pos (SI.rest_pos i) p
  rw [ratio, pace]
  field_simp

/-- The differentiated product, before reducing it to a bounded factor. -/
theorem ratio_rate_raw (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) (p j : Space) :
    ratio i α r k p *
      (Collision.H (SI.rest i) p * ((Collision.H r p)⁻¹ * ⟪p, j⟫) +
       Collision.H r p * ((Collision.H (SI.rest i) p)⁻¹ * ⟪p, j⟫)) +
    Collision.H (SI.rest i) p * Collision.H r p * fderiv ℝ (ratio i α r k) p j =
      k * SI.light / (2 * α) * (4 * ‖p‖ ^ 2 * ⟪p, j⟫) := by
  have dm : DifferentiableAt ℝ (Collision.H (SI.rest i)) p :=
    (Capped.shell_smooth (SI.rest_pos i)).differentiable (by simp) p
  have dr : DifferentiableAt ℝ (Collision.H r) p :=
    (Capped.shell_smooth h).differentiable (by simp) p
  have dw := (ratio_smooth i a h k).differentiable (by simp) p
  have ds : DifferentiableAt ℝ (fun q : Space => ‖q‖ ^ 2) p :=
    (contDiff_norm_sq ℝ (n:=∞)).differentiable (by simp) p
  have e := congrArg (fun f => fderiv ℝ f p j) (ratio_cleared i a h k)
  change fderiv ℝ (fun p => ratio i α r k p * (Collision.H (SI.rest i) * Collision.H r) p)
      p j = fderiv ℝ (fun p => k * SI.light / (2 * α) *
        ((fun q : Space => ‖q‖ ^ 2) ^ 2) p) p j at e
  rw [fderiv_fun_mul dw (dm.mul dr), fderiv_mul dm dr,
    fderiv_const_mul (ds.pow 2), fderiv_pow 2 ds, fderiv_norm_sq_apply] at e
  simp [shell_rate h, shell_rate (SI.rest_pos i)] at e
  convert e using 1 <;> ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
