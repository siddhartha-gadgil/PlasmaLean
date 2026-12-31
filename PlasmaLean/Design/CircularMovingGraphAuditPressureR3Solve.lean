/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Terminal

/-! # Passage to the exact Hamilton–Jacobi and straightening equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

namespace Start
variable {d : Course} {H : Hamiltonian} {g : Labels}
  (a : Start d H g)
include a

theorem close :
    Change (d.s/2) (solution H d.ω g) g (2*factor d.η d.ρ d.K d.s*d.e) := by
  have t (n : ℕ) := (a.stage n).change.mono (d.floor n) (d.total n)
  constructor
  · exact le_of_tendsto (a.periods.1.dist tendsto_const_nhds)
      (.of_forall fun n => (t n).first)
  · exact le_of_tendsto (a.periods.2.dist tendsto_const_nhds)
      (.of_forall fun n => (t n).second)
  · intro z hz
    exact le_of_tendsto ((a.state hz).dist tendsto_const_nhds)
      (.of_forall fun n => (t n).state z hz)
  · intro z hz
    have c := (((a.labels.2 _ hz).2.1.sub (a.periods.1.mul_const z.1)).sub
      (a.periods.2.mul_const z.2))
    exact le_of_tendsto (c.dist tendsto_const_nhds)
      (.of_forall fun n => (t n).potential z hz)

theorem control_limit : Controlled H (solution H d.ω g) (d.s/2) (d.ρ/2) (2*d.K) :=
  a.control.neighbour d.positive d.one (half_pos d.stripSize.1)
    (half_le_self d.stripSize.1.le) a.smooth (fun _ hz => (a.close.state _ hz).trans d.safe)

theorem solves : Solves H d.ω (solution H d.ω g) (d.s/2) := by
  intro z hz
  have p := half_pos d.positive
  have k : 1 ≤ 2*d.K := by linarith [d.one]
  have h := a.control_limit
  have u : |d.ω| ≤ 2*d.K := by linarith [d.one,d.bounded]
  obtain ⟨x,y⟩ := h.local_errors p k u hz
  have m := ball_mem_nhds ((solution H d.ω g).state z) (reach_pos p k)
  have i := x.hol.continuousOn.continuousAt m
  have j := y.hol.continuousOn.continuousAt m
  have t := a.state hz
  have b (n : ℕ) := (a.stage n).errors _ (smaller (d.floor n) hz)
  refine ⟨norm_le_zero_iff.mp ?_,norm_le_zero_iff.mp ?_,h.nz k hz⟩
  · exact le_of_tendsto_of_tendsto' (i.tendsto.comp t).norm (vanish d.e)
      (fun n => (b n).1)
  · exact le_of_tendsto_of_tendsto' (j.tendsto.comp t).norm (vanish d.e)
      (fun n => (b n).2)

end Start

def coefficient (η ρ K s : ℝ) := max 1 (20*factor η ρ K s)

structure Solved (H : Hamiltonian) (ω : ℝ) (g h : Labels) (s ρ K e C : ℝ) : Prop where
  controlled : Controlled H h (s/2) (ρ/2) (2*K)
  exact : Solves H ω h (s/2)
  distance : Size (s/2) h g (C*e)
  real : RealOn H g s ρ → g.real → h.real
  fixed : e = 0 → h = g

theorem Start.solved {d : Course} {H : Hamiltonian} {g : Labels} (a : Start d H g) :
    Solved H d.ω g (solution H d.ω g) d.s d.ρ d.K d.e (coefficient d.η d.ρ d.K d.s) := by
  refine ⟨a.control_limit,a.solves,?_,a.trace,?_⟩
  · have t := restrict_smooth a.control.smooth (half_le_self d.stripSize.1.le)
    exact (a.close.size a.smooth t).mono ((le_of_eq (by ring :
      10*(2*factor d.η d.ρ d.K d.s*d.e) = 20*factor d.η d.ρ d.K d.s*d.e)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) d.nonneg))
  · intro e
    exact solution_fixed d.stripSize.1 (a.errors.mono e.le)

theorem hjsolve_single {η ρ K s : ℝ} (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ)
    (k : 1 ≤ K) (u : s ∈ Ioc (0:ℝ) 1) {H : Hamiltonian} {ω e : ℝ} {g : Labels}
    (w : |ω| ≤ K) (j : ω ∈ retained η 3) (c : Controlled H g s ρ K)
    (b : Errors H ω g s e) (h : e ≤ threshold η ρ K s) :
    Solved H ω g (solution H ω g) s ρ K e (coefficient η ρ K s) := by
  let a : Course := ⟨η,ρ,K,ω,s,e,d,p,k,w,j,u,b.nonneg u.1,h⟩
  exact (show Start a H g from ⟨c,b⟩).solved

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
