/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Neighbour

/-! # Holomorphy and periodicity of the two residuals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s ρ K ω e : ℝ} {H : Hamiltonian} {g : Labels} {z : Angles}

private theorem angle_du {f : Angular} (h : ContDiffAt ℂ 2 f z) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y (0,1)) z :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem slice_diff (d : DifferentiableAt ℂ H (atLift g z)) :
    DifferentiableAt ℂ (slice H z) (g.phase z) :=
  d.comp (g.phase z) (hasFDerivAt_prodMk_right z.2 (g.phase z)).differentiableAt

namespace ChartBounds
variable (c : ChartBounds H g s ρ K) (p : 0 < ρ) (k : 1 ≤ K)
include c p k

theorem energy_strip (e₀ : Errors H ω g s e) :
    StripFunction s e (terms H g ω).E := by
  change StripFunction s e (fun y => (g.state y).2.2.2.1 - g.mom y * (g.state y).2.1 +
    H (atLift g y))
  refine ⟨?_,fun z hz => (e₀ z hz).1,?_,?_⟩
  · intro y hy
    have d := (c.disc _ hy).diff (mem_ball_self p)
    exact ((angle_du (c.smooth.w _ hy)).sub
      (((c.mom k).hol _ hy).mul (angle_du (c.smooth.x _ hy)))).add
        (d.comp y (c.at_diff k hy))
  · intro a b
    rw [(c.smooth.periods a b).1,(c.mom k).pa,c.at_x k,c.periodic.x]
    simp [atLift,Labels.phase]
  · intro a b
    rw [(c.smooth.periods a b).2,(c.mom k).pu,c.at_u k,c.periodic.u]
    rfl

theorem winding_strip (e₀ : Errors H ω g s e) :
    StripFunction s e (fun z => (jets H g ω z).R) := by
  change StripFunction s e (fun y => part H (atLift g y) -
    ((g.state y).2.1 + (ω:ℂ)*g.jac y))
  refine ⟨?_,fun z hz => (e₀ z hz).2,?_,?_⟩
  · intro y hy
    have d := (c.disc _ hy).part_diff (mem_ball_self p)
    exact (d.comp y (c.at_diff k hy)).sub
      ((angle_du (c.smooth.x _ hy)).add (differentiableAt_const _ |>.mul ((c.jac k).hol _ hy)))
  · intro a b
    rw [(c.smooth.periods a b).1,(c.jac k).pa,c.at_x k,c.periodic.part.x]
    simp [atLift,Labels.phase]
  · intro a b
    rw [(c.smooth.periods a b).2,(c.jac k).pu,c.at_u k,c.periodic.part.u]
    rfl

theorem divided_strip (e₀ : Errors H ω g s e) :
    StripFunction s (K*e) (terms H g ω).T := by
  have a := c.winding_strip p k e₀
  change StripFunction s (K*e) (fun z => (jets H g ω z).R / g.jac z)
  constructor
  · intro z hz
    simp only [div_eq_mul_inv]
    exact (a.hol _ hz).mul (((c.jac k).hol _ hz).inv (c.nz k hz))
  · intro z hz
    have kp : 0 < K := by linarith
    have j : ‖g.jac z‖⁻¹ ≤ K := by
      have l : 1/K ≤ ‖g.jac z‖ := (c.frame _ hz).lower
      simpa [one_div] using one_div_le_one_div_of_le (one_div_pos.mpr kp) l
    rw [norm_div,div_eq_mul_inv,mul_comm K]
    exact mul_le_mul (a.bound _ hz) j (by positivity) ((norm_nonneg _).trans (a.bound _ hz))
  · intro u v
    rw [a.pa,(c.jac k).pa]
  · intro u v
    rw [a.pu,(c.jac k).pu]

end ChartBounds

theorem increase {A B : ℝ} {f : Angular} (a : StripFunction s A f) (b : A ≤ B) :
    StripFunction s B f :=
  { a with bound := fun z h => (a.bound z h).trans b }

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
