/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Radius

/-! # Uniform local bounds for energy, winding and twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

open Setup JetData

def twistCost (ρ K : ℝ) := costP (ρ/2) (costP ρ K) * (2*K)^2
def errorCost (ρ K : ℝ) :=
  max ((2*K + ((2*K)*(2*K))*(2*K)) + K) (costP ρ K + (2*K + K*(2*K)))

def twistAt (H : Hamiltonian) (z : Angles) (v : State5) :=
  part (part H) (z.2,position v) / v.2.2.1^2

theorem twistCost_pos {ρ K : ℝ} (p : 0 < ρ) (k : 1 ≤ K) : 0 < twistCost ρ K := by
  have q : 0 < K := by linarith
  unfold twistCost costP
  positivity

private theorem phase_diff {v : State5} (n : v.2.2.1 ≠ 0) (u : ℂ) :
    DifferentiableAt ℂ (fun y : State5 => (u,position y)) v := by
  unfold position Setup.momentum
  fun_prop (disch := assumption)

namespace ChartBounds
variable {H : Hamiltonian} {g : Labels} {s ρ K ω : ℝ} {z : Angles}
  (c : ChartBounds H g s ρ K) (p : 0 < ρ) (k : 1 ≤ K)
include c p k

theorem local_twist (hz : z ∈ strip s) :
    LocalBound (twistAt H z) (g.state z) (reach ρ K) (twistCost ρ K) := by
  have Kp : 0 < K := by linarith
  have kk : 1 ≤ 2*K := by linarith
  have d := ((c.disc z hz).differentiate p).differentiate (half_pos p)
  have a := c.frame z hz
  have sub (y) (hy : y ∈ ball (g.state z) (reach ρ K)) :
      (z.2,position y) ∈ ball (atLift g z) (ρ/2/2) :=
    mem_ball.mpr ((a.close k (mem_ball.mp hy).le z.2).trans_lt (by linarith))
  constructor
  · intro y hy
    have n := (a.near k (mem_ball.mp hy).le).nz kk
    have D : DifferentiableAt ℂ (fun v : State5 => part (part H) (z.2,position v)) y :=
      (d.diff (sub y hy)).comp (g := part (part H)) y (phase_diff n z.2)
    change DifferentiableWithinAt ℂ (fun v : State5 => part (part H) (z.2,position v) / v.2.2.1^2) _ _
    apply DifferentiableAt.differentiableWithinAt
    simp only [div_eq_mul_inv]
    exact D.mul (DifferentiableAt.inv (by fun_prop) (pow_ne_zero 2 n))
  · intro y hy
    have b := a.near k (mem_ball.mp hy).le
    have j : ‖y.2.2.1‖⁻¹ ≤ 2*K := by
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) b.lower
    rw [twistAt,norm_div,div_eq_mul_inv,norm_pow,← inv_pow]
    exact mul_le_mul (d.bound _ (sub y hy))
      (pow_le_pow_left₀ (by positivity) j 2) (by positivity) (by unfold costP; positivity)

theorem local_errors (w : |ω| ≤ K) (hz : z ∈ strip s) :
    LocalBound (JetData.energy (slice H z)) (g.state z) (reach ρ K) (errorCost ρ K) ∧
    LocalBound (JetData.winding ω (slice (part H) z)) (g.state z) (reach ρ K) (errorCost ρ K) := by
  have Kp : 0 < K := by linarith
  have kk : 1 ≤ 2*K := by linarith
  have d := c.disc z hz
  have b := d.differentiate p
  have a := c.frame z hz
  have sub (y) (hy : y ∈ ball (g.state z) (reach ρ K)) :
      (z.2,position y) ∈ ball (atLift g z) (ρ/2) :=
    mem_ball.mpr ((a.close k (mem_ball.mp hy).le z.2).trans_lt (by linarith))
  have i : ball (atLift g z) (ρ/2) ⊆ ball (atLift g z) ρ :=
    ball_subset_ball (half_le_self p.le)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro y hy
    have n := (a.near k (mem_ball.mp hy).le).nz kk
    have A : DifferentiableAt ℂ (fun v : State5 => v.2.2.2.1 - Setup.momentum v * v.2.1) y := by
      unfold Setup.momentum
      fun_prop (disch := assumption)
    exact (A.add ((d.diff (i (sub y hy))).comp y (phase_diff n z.2))).differentiableWithinAt
  · intro y hy
    have f := a.near k (mem_ball.mp hy).le
    have m := (norm_mul_le (Setup.momentum y) y.2.1).trans
      (mul_le_mul (f.momentum kk) f.xu (norm_nonneg _) (by positivity))
    exact le_max_of_le_left ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le_of_le f.wu m) (d.bound _ (i (sub y hy)))))
  · intro y hy
    have n := (a.near k (mem_ball.mp hy).le).nz kk
    have A : DifferentiableAt ℂ (fun v : State5 => v.2.1 + (ω:ℂ)*v.2.2.1) y := by fun_prop
    exact (((b.diff (sub y hy)).comp y (phase_diff n z.2)).sub A).differentiableWithinAt
  · intro y hy
    have f := a.near k (mem_ball.mp hy).le
    have u : ‖(ω : ℂ)‖ ≤ K := by simpa using w
    have m := (norm_mul_le (ω:ℂ) y.2.2.1).trans
      (mul_le_mul u f.xa (norm_nonneg _) Kp.le)
    exact le_max_of_le_right (norm_sub_le_of_le (b.bound _ (sub y hy))
      ((norm_add_le _ _).trans (add_le_add f.xu m)))

end ChartBounds

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
