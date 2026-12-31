/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Parameter

/-! # Joint analyticity on a moving momentum domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {U : Set ℂ} {s ρ K : ℝ} {g : Lift} {H : ℂ → Hamiltonian} {z : Angles} {t : ℂ}

theorem Joint.point (j : Joint g U s) (u : t ∈ U) (m : z ∈ strip s) :
    DifferentiableAt ℂ (fun v => (g v).state z) t :=
  (j.state (t,z) ⟨u,m⟩).differentiableAt.comp (g := fun p : Phase => (g p.1).state p.2) t
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) t z).differentiableAt

theorem Joint.center (j : Joint g U s) (u : t ∈ U) (m : z ∈ strip s)
    (n : (g t).jac z ≠ 0) : DifferentiableAt ℂ (fun v => atLift (g v) z) t := by
  have a := j.point u m
  have b : DifferentiableAt ℂ (fun v => (g v).mom z) t := by
    unfold Labels.mom
    simp only [div_eq_mul_inv]
    exact a.snd.snd.snd.snd.mul (a.snd.snd.fst.inv n)
  exact (differentiableAt_const z.2).prodMk (a.fst.prodMk b)

theorem Varies.joint (v : Varies H g U s ρ) (o : IsOpen U) (u : t ∈ U)
    (m : z ∈ strip s) (p : 0 < ρ) (k : 1 ≤ K)
    (j : Joint g U s) (c : ∀ t ∈ U, ChartBounds (H t) (g t) s ρ K) :
    AnalyticAt ℂ (Function.uncurry H) (t,atLift (g t) z) := by
  let w := atLift (g t) z
  have cp := (j.center u m ((c t u).nz k m)).continuousAt
  obtain ⟨r,pr,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds u) (cp.preimage_mem_nhds (ball_mem_nhds w
      (show 0 < ρ/4 by positivity))))
  have sub {a : ℂ} (ha : a ∈ ball t r) {b : Phase} (hb : b ∈ ball w (ρ/4)) :
      b ∈ ball (atLift (g a) z) (ρ/2) := by
    have d : dist (atLift (g a) z) w < ρ/4 := (h ha).2
    apply mem_ball.mpr
    exact (dist_triangle _ w _).trans_lt (by
      rw [dist_comm w (atLift _ _)]
      linarith [mem_ball.mp hb])
  have l : ∀ a ∈ ball t r, ∀ b ∈ ball w (ρ/4),
      b ∈ ball (atLift (g a) z) ρ :=
    fun _ ha _ hb => ball_subset_ball (half_le_self p.le) (sub ha hb)
  refine PressureAudit.joint (F := H) isOpen_ball isOpen_ball
    (fun b hb a ha => v a (h ha).1 z m b (l _ ha _ hb))
    (fun a ha b hb => ((c a (h ha).1).disc _ m).diff (l _ ha _ hb))
    (B := costP ρ K) ?_ _ ⟨mem_ball_self pr,mem_ball_self (show 0 < ρ/4 by positivity)⟩
  intro a ha b hb
  have d := (c a (h ha).1).disc _ m
  have i : ball b (ρ/2) ⊆ ball (atLift (g a) z) ρ :=
    ball_subset_ball' (by linarith [mem_ball.mp (sub ha hb)])
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (d.hol.mono i) _ (half_pos p)
  intro y hy
  rw [mem_closedBall,dist_eq_norm]
  exact norm_sub_le_of_le (d.bound _ (i hy)) (d.bound _ (l a ha b hb))

theorem joint_part {x : ℂ × Phase} (d : AnalyticAt ℂ (Function.uncurry H) x) :
    AnalyticAt ℂ (fun p : ℂ × Phase => part (H p.1) p.2) x := by
  have a := partial_joint d ((0,0,1) : Phase)
  apply a.congr
  filter_upwards [d.eventually_analyticAt] with p hp
  have b : DifferentiableAt ℂ (H p.1) p.2 := hp.differentiableAt.comp (g := Function.uncurry H) p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2).differentiableAt
  exact (part_eq b).symm

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
