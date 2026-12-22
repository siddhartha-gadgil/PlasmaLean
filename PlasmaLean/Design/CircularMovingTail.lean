/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpOrbit

/-! # Quadratic period remainder after the first Newton correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

def Budget.tailFactor (d : Budget) := 2*d.D*d.B*d.A

theorem Budget.quadratic_tail (d : Budget) :
    (∑' n, d.cost (1+n)) ≤ d.tailFactor * (d.e 0)^2 := by
  have pb := zero_lt_one.trans_le d.hb
  let e := fun n => d.B*d.e (n+1)
  have nn (n) : 0 ≤ e n := mul_nonneg pb.le (d.hn _)
  have st (n) : e (n+1) ≤ d.A * d.B^n * (e n)^2 := by
    exact (mul_le_mul_of_nonneg_left (d.step (n+1)) pb.le).trans_eq (by unfold e; ring)
  have sm : d.A*d.B*e 0 ≤ 1/2 := by
    have t := (newton_decay d.ha d.hb d.hn d.step d.small).1 1
    unfold e
    norm_num at t ⊢
    linarith
  have t := (newton_decay d.ha d.hb nn st sm).2.2
  have u : (fun n => d.cost (1+n)) = fun n => d.D*(d.B^n*e n) := by
    funext n
    unfold cost e
    rw [add_comm 1 n]
    ring
  rw [u,tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left t d.hd).trans ?_
  have bd := mul_le_mul_of_nonneg_left (d.step 0) (mul_nonneg d.hd pb.le)
  unfold e tailFactor
  norm_num at bd ⊢
  linarith

theorem Setup.Sequence.period_tail {q : Plan} {u : Setup q} {freq : ℝ}
    {w : Allowed q freq} {G : ℕ → Lift} (h : u.Sequence w G) {b : ℂ}
    (seed : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = b)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ) {z : ℂ}
    (lim : Tendsto (fun i => (G i t).b) atTop (𝓝 z)) :
    ‖z - (G 1 t).b‖ ≤ q.run.budget.tailFactor * q.e^2 := by
  have d := h.disc_centered seed
  have step (n : ℕ) : dist (G n t).b (G (n+1) t).b ≤ q.run.budget.cost n := by
    simpa only [dist_sub_right] using d.step n t ht
  rw [← dist_eq_norm,dist_comm]
  have tail := q.run.budget.quadratic_tail
  rw [q.run.initial] at tail
  exact (dist_le_tsum_of_dist_le_of_tendsto _ step q.run.budget.summable lim 1).trans
    tail

end PlasmaLean.Circular.CoilControl.Newton
