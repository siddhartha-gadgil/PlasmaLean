/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Regular

/-! # Quadratic residual control without normalising the Jacobian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

namespace Test
variable (a : Test) {H : Hamiltonian} {g : Labels}

theorem quadratic (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e)
    (small : amp a.scale (a.K*a.K) * size a.scale ≤ reach a.ρ a.K / 2) :
    Errors H a.ω (correct H a.ω g) (a.s-4*a.δ)
      (Newton.loss a.scale (a.K*a.K) (reach a.ρ a.K) (errorCost a.ρ a.K) *
        a.scale.e^2 / a.δ^24) := by
  intro z hz
  have h := a.outer hz
  have reg := a.regular c b
  have base := g.base a.ω (slice H) (slice (part H)) (c.nz a.one h)
  have eq : (correct H a.ω g).state z = (jets H g a.ω z).base +
      (jets H g a.ω z).delta ((terms H g a.ω).step a.ω z) :=
    reg.read_update (a.inner hz) ((c.smooth.x z h).differentiableAt (by norm_num))
      ((c.smooth.w z h).differentiableAt (by norm_num)) base
  have d := c.disc z h
  have dh := (slice_diff (d.diff (mem_ball_self a.positive))).hasFDerivAt
  have dv := (slice_diff (d.part_diff (mem_ball_self a.positive))).hasFDerivAt
  rw [gradient_eq (fderiv ℂ (slice H z) _)] at dh
  rw [gradient_eq (fderiv ℂ (slice (part H) z) _)] at dv
  have v := c.local_errors a.positive a.one a.bounded h
  rw [base] at v
  have e := reg.quadratic (reach_pos a.positive a.one) small (a.inner hz)
    (H := slice H z) (V := slice (part H) z) rfl rfl dh dv v.1 v.2
  change ‖JetData.energy (slice H z) ((correct H a.ω g).state z)‖ ≤ _ ∧
    ‖JetData.winding a.ω (slice (part H) z) ((correct H a.ω g).state z)‖ ≤ _
  rw [eq]
  exact e

end Test

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
