/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidRadial

/-! # The log derivative of the regularized momentum multiplier -/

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

theorem weight_product (i : Fin 4) (q : 0 < t) :
    (fun p : Space => Capped.shellEnergy (SI.rest i) p * Capped.shellEnergy t⁻¹ p *
      weight i t p) = (fun p => SI.light / (2*t) * (‖p‖^2)^2) := by
  ext p
  have := energy_pos (SI.rest_pos i) p
  have := energy_pos (inv_pos.mpr q) p
  unfold weight
  have z := energy_pos (show 0 < 1/t by positivity) p
  field_simp

theorem product_derivative (i : Fin 4) (q : 0 < t) (p v : Space) :
    let h := Capped.shellEnergy (SI.rest i) p
    let d := Capped.shellEnergy t⁻¹ p
    h*d * fderiv ℝ (weight i t) p v +
      weight i t p * (h * (d⁻¹ * ⟪p,v⟫) + d * (h⁻¹ * ⟪p,v⟫)) =
      SI.light/(2*t) * (4*‖p‖^2*⟪p,v⟫) := by
  intro h d
  have a := (Capped.shell_smooth (SI.rest_pos i)).differentiable (by simp) p
  have b := (Capped.shell_smooth (inv_pos.mpr q)).differentiable (by simp) p
  have c := (smooth i q).differentiable (by simp) p
  have n : DifferentiableAt ℝ (fun x : Space => ‖x‖^2) p :=
    (hasFDerivAt_id (𝕜:=ℝ) p).norm_sq.differentiableAt
  have e := congrArg (fun f => fderiv ℝ f p v) (weight_product i q)
  rw [fderiv_fun_mul (a.fun_mul b) c, fderiv_fun_mul a b,
    fderiv_const_mul (n.fun_pow 2), fderiv_fun_pow 2 n, fderiv_norm_sq_apply] at e
  simp [shell_derivative (SI.rest_pos i),shell_derivative (inv_pos.mpr q),
    Capped.speedField,real_inner_smul_left] at e
  unfold h d
  linarith only [e]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
