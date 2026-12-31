/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripSolve
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3ParameterDomain

/-! # The parameter law on moving open Hamiltonian domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s ρ K : ℝ} {U : Set ℂ} {H : ℂ → Hamiltonian}
  {g : Lift} {D : ℂ → Set Phase}

/-- The representatives outside the strip do not impose any conditions
on holomorphic dependence within the strip. -/
theorem Separate.extend (a : Separate g U s) :
    Separate (fun t => extendLift s (g t)) U s := by
  constructor
  · intro z hz t ht
    have eq : (fun t => (extendLift s (g t)).X z) = fun t => (g t).X z :=
      funext fun _ => (extend_x hz).eq_of_nhds
    rw [eq]
    exact a.X z hz t ht
  intro z hz t ht
  have eq : (fun t => (extendLift s (g t)).W z) = fun t => (g t).W z :=
    funext fun _ => (extend_w hz).eq_of_nhds
  rw [eq]
  exact a.W z hz t ht

/-- Each prescribed polydisc remains available at nearby parameters.
This gives equality of germs for each fixed phase point. The sets `D t`
can vary without any continuity assumption of their own. -/
theorem Varies.extend (v : Varies H g U s ρ) (o : IsOpen U)
    (ps : 0 < s) (p : 0 < ρ) (k : 1 ≤ K)
    (c : ∀ t ∈ U, LocalControlled (D t) (H t) (g t) s ρ K) (a : Separate g U s) :
    Varies (fun t => extendH (D t) (H t)) (fun t => extendLift s (g t)) U s ρ := by
  intro t ht z hz x hx
  let f := fun y => extendLift s (g y)
  have b (u) (hu : u ∈ U) := ((c u hu).extend ps p).toChartBounds
  have j : Joint f U s := a.extend.jointly o b ps
  have con := (j.center ht hz ((b t ht).nz k hz)).continuousAt
  rw [extend_atLift hz] at hx
  apply (v t ht z hz x hx).congr_of_eventuallyEq
  have near : ∀ᶠ u in 𝓝 t, atLift (f u) z ∈ ball x ρ :=
    con.eventually (isOpen_ball.eventually_mem (by
      change atLift (extendLift s (g t)) z ∈ ball x ρ
      rw [extend_atLift hz,mem_ball,dist_comm]
      exact hx))
  filter_upwards [o.eventually_mem ht,near] with u hu h
  apply indicator_of_mem
  apply (c u hu).inside z hz
  rw [mem_ball,dist_comm,← extend_atLift hz]
  exact h

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
