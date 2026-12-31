/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Data

/-! # Momentum derivatives on local pressure polydiscs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {H : Hamiltonian} {v w : Phase} {ρ K : ℝ}

theorem Periodic.part (h : Periodic H) : Periodic (PressureAudit.part H) := by
  constructor
  · intro u x p
    have a := affine_period_deriv (f := fun y : Angles => H (u,y))
      (v := (2*π,0)) (c := 0) (fun ⟨x,p⟩ => by simpa using h.x u x p) (x,p)
    simp only [Prod.mk_add_mk,add_zero] at a
    exact DFunLike.congr_fun a (0,1)
  · intro u x p
    have a : (fun y : Angles => H (u+2*π,y)) = (fun y : Angles => H (u,y)) :=
      funext fun ⟨x,p⟩ => h.u u x p
    change fderiv ℂ (fun y : Angles => H (u+2*π,y)) (x,p) (0,1) = _
    rw [a]
    rfl

theorem part_eq (h : DifferentiableAt ℂ H v) :
    part H v = fderiv ℂ H v (0,0,1) := by
  have a := h.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) v.1 v.2)
  exact DFunLike.congr_fun a.fderiv (0,1)

def costP (ρ K : ℝ) := (K + K)/(ρ/2)

namespace Disc

variable (d : Disc H w ρ K)
include d

theorem diff (m : v ∈ ball w ρ) : DifferentiableAt ℂ H v :=
  d.hol.differentiableAt (isOpen_ball.mem_nhds m)

theorem part_diff (m : v ∈ ball w ρ) : DifferentiableAt ℂ (part H) v := by
  have f := (d.hol.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds m)).fderiv
  have t := (ContinuousLinearMap.apply ℂ ℂ ((0,0,1) : Phase)).differentiableAt.comp v
    f.differentiableAt
  apply t.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds m] with x hx
  exact part_eq (d.diff hx)

/-- Schwarz on the smaller polydisc gives the derivative estimate without
a global extension of the Hamiltonian. -/
theorem differentiate (p : 0 < ρ) : Disc (part H) w (ρ/2) (costP ρ K) := by
  have i : ball w (ρ/2) ⊆ ball w ρ := ball_subset_ball (half_le_self p.le)
  refine ⟨fun _ hy => (d.part_diff (i hy)).differentiableWithinAt,?_⟩
  intro v hv
  have sub : ball v (ρ/2) ⊆ ball w ρ :=
    ball_subset_ball' (by linarith [mem_ball.mp hv])
  have a : MapsTo H (ball v (ρ/2)) (closedBall (H v) (K+K)) := fun y hy =>
    mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact norm_sub_le_of_le (d.bound _ (sub hy)) (d.bound _ (i hv)))
  have b := Complex.norm_fderiv_le_div_of_mapsTo_ball (d.hol.mono sub) a (half_pos p)
  rw [part_eq (d.diff (i hv))]
  simpa [Prod.norm_def,costP] using ContinuousLinearMap.le_of_opNorm_le _ b
    ((0,0,1) : Phase)

end Disc

theorem local_variation {F : State5 → ℂ} {x y : State5} (p : 0 < ρ)
    (a : LocalBound F x ρ K) (hy : dist y x < ρ) :
    dist (F y) (F x) ≤ (K+K)/ρ * dist y x := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball a.hol _ hy
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact norm_sub_le_of_le (a.bound _ hz) (a.bound _ (mem_ball_self p))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
