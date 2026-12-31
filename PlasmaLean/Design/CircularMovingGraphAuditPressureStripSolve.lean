/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripDomain
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Solve

/-! # The pressure solution for Hamiltonians and labels on their original open domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}
variable {η : ℝ} {U : Set Phase}

def localSolution (U : Set Phase) (H : Hamiltonian) (ω s : ℝ) (g : Labels) : Labels :=
  solution (extendH U H) ω (extendLift s g)

/-- Solve from the strip hypotheses alone. Both errors vanish for the original
Hamiltonian. Exact inputs are fixed as lifts on the given domain, including
their two periods. -/
theorem hjsolve_open (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ) (k : 1 ≤ K)
    (u : s ∈ Ioc (0:ℝ) 1) (w : |ω| ≤ K) (j : ω ∈ retained η 3)
    (c : LocalControlled U H g s ρ K)
    (b : Errors H ω g s e) (h : e ≤ threshold η ρ K s) :
    let y := localSolution U H ω s g
    y.Smooth (s/2) ∧ (∀ z ∈ strip (s/2), atLift y z ∈ U) ∧
    Solves H ω y (s/2) ∧ Size (s/2) y g (coefficient η ρ K s * e) ∧
    (RealOn H g s ρ → g.real → y.real) ∧
    (e = 0 → y.b = g.b ∧ y.c = g.c ∧ EqOn y.X g.X (strip s) ∧ EqOn y.W g.W (strip s)) := by
  let a : Course := ⟨η,ρ,K,ω,s,e,d,p,k,w,j,u,b.nonneg u.1,h⟩
  have start : Start a (extendH U H) (extendLift s g) := ⟨c.extend u.1 p,c.errors p b⟩
  have r := start.solved
  have le := half_le_self u.1.le
  have near (z) (hz : z ∈ strip (s/2)) : dist ((localSolution U H ω s g).state z)
      ((extendLift s g).state z) ≤ reach ρ K :=
    ((start.close.state z hz).trans a.safe).trans (margin_lt p k).le
  obtain ⟨within,solves⟩ := c.restrict p k le near r.exact
  refine ⟨start.smooth,within,solves,size_on_strip le r.distance,
    fun rh rg => r.real (c.real rh) (extend_real u.1 rg),?_⟩
  intro zero
  have fix : localSolution U H ω s g = extendLift s g := r.fixed zero
  rw [fix]
  exact ⟨rfl,rfl,fun _ hz => (extend_x hz).eq_of_nhds,fun _ hz => (extend_w hz).eq_of_nhds⟩

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
