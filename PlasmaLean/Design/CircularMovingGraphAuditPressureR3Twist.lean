/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Bounds

/-! # A holomorphic twist with no pointwise positivity assumption -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {H : Hamiltonian} {g : Labels} {s ρ K : ℝ} {z : Angles}

namespace ChartBounds
variable (c : ChartBounds H g s ρ K) (p : 0 < ρ) (k : 1 ≤ K)
include c k

theorem nz (hz : z ∈ strip s) : g.jac z ≠ 0 := (c.frame _ hz).nz k

theorem jac : StripFunction s (K*K) g.jac :=
  c.smooth.jac_strip fun z h => (c.frame z h).xa.trans (by nlinarith)

theorem mom : StripFunction s (K*K) g.mom :=
  c.smooth.mom_strip (fun _ hz => c.nz k hz) (fun z h => (c.frame z h).momentum k)

theorem at_diff (hz : z ∈ strip s) : DifferentiableAt ℂ (atLift g) z :=
  differentiableAt_snd.prodMk (((c.smooth.x _ hz).differentiableAt (by norm_num)).prodMk
    ((c.mom k).hol _ hz))

theorem at_x (a b : ℂ) :
    atLift g (a+2*π,b) = (b,g.X (a,b)+2*π,g.mom (a,b)) := by
  simp only [atLift,Labels.phase,c.smooth.xa,(c.mom k).pa]

theorem at_u (a b : ℂ) :
    atLift g (a,b+2*π) = (b+2*π,g.X (a,b),g.mom (a,b)) := by
  simp only [atLift,Labels.phase,c.smooth.xu,(c.mom k).pu]

include p

theorem twist_strip : StripFunction s (twistCost ρ K) (Q H g) := by
  constructor
  · intro z hz
    have D := ((c.disc _ hz).differentiate p).part_diff (mem_ball_self (half_pos p))
    have a : DifferentiableAt ℂ (fun z => part (part H) (atLift g z)) z :=
      D.comp z (c.at_diff k hz)
    unfold Q
    simp only [div_eq_mul_inv]
    exact a.mul (((c.jac k).hol _ hz).pow 2 |>.inv (pow_ne_zero 2 (c.nz k hz)))
  · intro z hz
    exact (c.local_twist p k hz).bound _ (mem_ball_self (reach_pos p k))
  · intro a b
    rw [Q,c.at_x k,c.periodic.part.part.x,(c.jac k).pa]
    rfl
  · intro a b
    rw [Q,c.at_u k,c.periodic.part.part.u,(c.jac k).pu]
    rfl

end ChartBounds

theorem diff_mean {s A B d : ℝ} {f g : Angular} (ps : 0 < s)
    (h : StripFunction s A f) (i : StripFunction s B g)
    (b : ∀ z ∈ strip s, dist (f z) (g z) ≤ d) :
    dist (mean f) (mean g) ≤ d := by
  have n := i.negative
  have m : StripFunction s d (fun z => f z + -g z) := {
    h.plus n with bound := fun z hz => by simpa [dist_eq_norm,sub_eq_add_neg] using b z hz }
  have v := mean_bound ps m
  rw [mean_add (h.trace ps) (n.trace ps)] at v
  have e : mean (fun z => -g z) = -mean g := by simpa using mean_mul (-1) g
  rw [e] at v
  simpa [dist_eq_norm,sub_eq_add_neg] using v

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
