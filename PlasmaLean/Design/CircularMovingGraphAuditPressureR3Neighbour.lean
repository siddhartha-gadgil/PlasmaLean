/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Twist

/-! # Persistence of the real part of the mean twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s s' ρ K : ℝ} {H : Hamiltonian} {g h : Labels}

def twistSlope (ρ K : ℝ) := (twistCost ρ K + twistCost ρ K) / reach ρ K
def margin (ρ K : ℝ) := min (reach ρ K / 2) ((1/(2*K)) / twistSlope ρ K)

theorem twistSlope_pos (p : 0 < ρ) (k : 1 ≤ K) : 0 < twistSlope ρ K :=
  div_pos (add_pos (twistCost_pos p k) (twistCost_pos p k)) (reach_pos p k)

theorem margin_pos (p : 0 < ρ) (k : 1 ≤ K) : 0 < margin ρ K := by
  have a : 0 < K := by linarith
  exact lt_min (half_pos (reach_pos p k)) (div_pos (by positivity) (twistSlope_pos p k))

theorem margin_lt (p : 0 < ρ) (k : 1 ≤ K) : margin ρ K < reach ρ K :=
  (min_le_left _ _).trans_lt (half_lt_self (reach_pos p k))

theorem Controlled.neighbour (c : Controlled H g s ρ K) (p : 0 < ρ) (k : 1 ≤ K)
    (ps : 0 < s') (l : s' ≤ s) (m : h.Smooth s')
    (d : ∀ z ∈ strip s', dist (h.state z) (g.state z) ≤ margin ρ K) :
    Controlled H h s' (ρ/2) (2*K) := by
  have kk : 1 ≤ 2*K := by linarith
  have a (z) (hz : z ∈ strip s') := c.frame _ (smaller l hz)
  have b (z) (hz : z ∈ strip s') := (d z hz).trans_lt (margin_lt p k)
  have n : ChartBounds H h s' (ρ/2) (2*K) := by
    refine ⟨c.periodic,m,fun z hz => (a z hz).near k (b z hz).le,?_⟩
    intro z hz
    have u : dist (atLift h z) (atLift g z) ≤ ρ/8 :=
      (a z hz).close k (b z hz).le z.2
    have i : ball (atLift h z) (ρ/2) ⊆ ball (atLift g z) ρ :=
      ball_subset_ball' (by linarith)
    have f := c.disc _ (smaller l hz)
    exact ⟨f.hol.mono i,fun _ hx => (f.bound _ (i hx)).trans (by linarith)⟩
  have e (z) (hz : z ∈ strip s') : dist (Q H h z) (Q H g z) ≤ 1/(2*K) := by
    refine (local_variation (reach_pos p k) (c.local_twist p k (smaller l hz))
      (b z hz)).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (twistSlope_pos p k)).mp ((d z hz).trans (min_le_right _ _))
  have u := diff_mean ps (n.twist_strip (half_pos p) kk) ((c.twist_strip p k).restrict l) e
  rw [dist_comm,dist_eq_norm] at u
  have t := (Complex.re_le_norm _).trans u
  rw [Complex.sub_re] at t
  refine ⟨n,?_⟩
  have kp : 0 < K := by linarith
  have j : 1/K = 1/(2*K) + 1/(2*K) := by field_simp; ring
  linarith [c.twist]

theorem Controlled.real_neighbour (c : Controlled H g s ρ K) (p : 0 < ρ) (k : 1 ≤ K)
    (r : RealOn H g s ρ) (l : s' ≤ s)
    (d : ∀ z ∈ strip s', dist (h.state z) (g.state z) ≤ margin ρ K) :
    RealOn H h s' (ρ/2) := by
  intro z hz v hv
  have u : dist (atLift h z) (atLift g z) ≤ ρ/8 :=
    (c.frame _ (smaller l hz)).close k ((d z hz).trans (margin_lt p k).le) z.2
  exact r _ (smaller l hz) _ (ball_subset_ball' (by linarith) hv)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
