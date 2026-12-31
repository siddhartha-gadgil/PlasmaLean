/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Cauchy

/-! # One radius for the momentum quotient around every admissible state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

open Setup

def ratioCost (K : ℝ) := 1 + (1+K*K)*(2*K)
def reach (ρ K : ℝ) := min (1/(2*K)) ((ρ/8)/ratioCost K)

variable {K ρ : ℝ} {v y : State5}

theorem ratio_one (k : 1 ≤ K) : 1 ≤ ratioCost K := by
  have p : 0 < K := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem reach_pos (p : 0 < ρ) (k : 1 ≤ K) : 0 < reach ρ K := by
  have q : 0 < K := by linarith
  unfold reach ratioCost
  positivity

theorem Frame.nz (a : Frame K v) (k : 1 ≤ K) : v.2.2.1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) a.lower)

theorem Frame.momentum (a : Frame K v) (k : 1 ≤ K) : ‖Setup.momentum v‖ ≤ K*K := by
  have p : 0 < K := by linarith
  rw [Setup.momentum,norm_div,div_eq_mul_inv]
  refine mul_le_mul a.wa ?_ (inv_nonneg.mpr (norm_nonneg _)) p.le
  simpa [one_div] using one_div_le_one_div_of_le (one_div_pos.mpr p) a.lower

theorem Frame.near (a : Frame K v) (k : 1 ≤ K) (d : dist y v ≤ reach ρ K) :
    Frame (2*K) y := by
  have p : 0 < K := by linarith
  have b : 1/(2*K) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e := d.trans (show reach ρ K ≤ 1/(2*K) from min_le_left _ _)
  simp only [Prod.dist_eq,max_le_iff] at e
  have up {x w : ℂ} (l : ‖w‖ ≤ K) (m : dist x w ≤ 1/(2*K)) : ‖x‖ ≤ 2*K := by
    rw [dist_eq_norm] at m
    linarith [norm_sub_norm_le x w]
  refine ⟨?_,up a.xa e.2.2.1,up a.xu e.2.1,up a.wa e.2.2.2.2,up a.wu e.2.2.2.1⟩
  have j := e.2.2.1
  rw [dist_comm,dist_eq_norm] at j
  have r : 1/K = 1/(2*K) + 1/(2*K) := by field_simp; ring
  linarith [a.lower,norm_sub_norm_le v.2.2.1 y.2.2.1]

/-- Moving the four first derivatives and X by at most `reach` preserves
a fixed fraction of the original polydisc, regardless of the size of X. -/
theorem Frame.close (a : Frame K v) (k : 1 ≤ K) (d : dist y v ≤ reach ρ K) (u : ℂ) :
    dist (u,position y) (u,position v) ≤ ρ/8 := by
  have kp : 0 < K := by linarith
  have q : 0 < ratioCost K := by linarith [ratio_one k]
  have b : Frame (2*K) y := a.near k d
  have r : dist y v * ratioCost K ≤ ρ/8 :=
    (le_div_iff₀ q).mp (d.trans (min_le_right _ _))
  refine le_trans ?_ r
  have h : dist y v ≤ dist y v * ratioCost K :=
    le_mul_of_one_le_right dist_nonneg (ratio_one k)
  have w : dist y.2.2.2.2 v.2.2.2.2 ≤ dist y v := by
    simp only [Prod.dist_eq]; exact le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _)))
  have j : dist y.2.2.1 v.2.2.1 ≤ dist y v := by
    simp only [Prod.dist_eq]; exact le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))
  have x : dist y.1 v.1 ≤ dist y v := by rw [Prod.dist_eq (x := y)]; exact le_max_left _ _
  rw [Prod.dist_eq (x := (u,position y)),dist_self,max_le_iff]
  change 0 ≤ _ ∧ dist (position y) (position v) ≤ _
  rw [Prod.dist_eq (x := position y),max_le_iff]
  unfold position
  refine ⟨dist_nonneg.trans h,x.trans h,?_⟩
  have i : ‖y.2.2.1‖⁻¹ ≤ 2*K := by
    simpa [one_div] using one_div_le_one_div_of_le (by positivity) b.lower
  have id : Setup.momentum y - Setup.momentum v =
      ((y.2.2.2.2-v.2.2.2.2) - Setup.momentum v*(y.2.2.1-v.2.2.1)) / y.2.2.1 := by
    have nz := a.nz k
    have ny := b.nz (by linarith)
    unfold Setup.momentum
    field_simp
    ring
  rw [dist_eq_norm] at w j ⊢
  rw [id,norm_div,div_eq_mul_inv]
  have m : ‖Setup.momentum v*(y.2.2.1-v.2.2.1)‖ ≤ K*K * dist y v :=
    (norm_mul_le _ _).trans (mul_le_mul (a.momentum k) j (norm_nonneg _) (by positivity))
  refine (mul_le_mul (norm_sub_le_of_le w m) i (by positivity) (by positivity)).trans ?_
  unfold ratioCost
  linarith [dist_nonneg (x := y) (y := v)]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
