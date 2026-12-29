/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseFamily

/-! # A quantitative lower bound on the cost of a permitted Newton step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace KAMCost

open PlasmaLean.Circular.CoilControl.Newton

/-- Cost paid by the existing analytic majorant even at unit
strip loss. The nearest integer already bounds γ at n=1. -/
theorem divisor_floor (p : Scale) :
    p.γ ≤ 1/2 ∧ 3538944 ≤ Scale.C₁ p.γ := by
  have g : p.γ ≤ 1/2 := by
    have a := p.hw 1 Nat.one_pos (round p.ω)
    simpa using a.trans (by simpa using abs_sub_round p.ω :
      |(↑(1:ℕ):ℝ)*p.ω-↑(round p.ω)| ≤ 1/2)
  have l : 3538944 ≤ Scale.C₁ p.γ := by
    rw [Scale.C₁,le_div_iff₀ p.hp]
    linarith only [g]
  exact ⟨g,l⟩

variable {q : Plan} {ξ : ℝ}

theorem center (u : Newton.Setup q) :
    u.tube 0 0 ((u.seed 0).state 0) := by
  have ps : 0 < q.s := q.run.init ▸
    (lt_trans (mul_pos (by norm_num : (0:ℝ) < 2) (q.run.pos 0)) (q.run.room 0))
  exact ⟨mem_ball_self q.disc,by simp [Newton.strip,ps],
    by rw [dist_self]; exact (half_pos q.hr).le⟩

theorem tube_constants {u : Newton.Setup q} (h : u.Tube ξ) : 1 ≤ q.L ∧ q.m ≤ q.M := by
  have t := center u
  obtain ⟨a,_,b⟩ := h.bounds 0 0 _ t
  rw [u.J 0 t.1 0 t.2.1,norm_one] at a
  have e : (0:Newton.Angles) = ((↑(0:ℝ):ℂ),(↑(0:ℝ):ℂ)) := by
    rw [Complex.ofReal_zero]
    rfl
  have k := h.lower 0 0 0 ((u.seed 0).state 0) (by rw [← e]; exact t)
  rw [← e] at k
  exact ⟨a,k.trans ((Complex.re_le_norm _).trans b)⟩

/-- The neighbourhood bound controls the winding residual when
only the second component is varied. That component enters with
coefficient −1, independently of the underlying metric. -/
theorem winding_bound {u : Newton.Setup q} (h : u.Tube ξ) : q.r ≤ 4*q.B := by
  let v := (u.seed 0).state 0
  let y : Newton.State5 := (v.1,v.2.1+↑(q.r/2),v.2.2)
  have j : y ∈ ball v q.r := by
    rw [mem_ball,dist_eq_norm]
    have k := q.hr
    simp [y,Prod.norm_def,max_lt_iff,k,abs_of_pos k,half_lt_self k]
  let f := Newton.JetData.winding (ξ:ℂ) (u.V 0 0)
  have b := (h.localBound 0 0 v (center u)).2
  have w := norm_sub_le (f v) (f y)
  have e : f v - f y = ↑(q.r/2) := by
    unfold f Newton.JetData.winding
    dsimp [y]
    ring
  rw [e,Complex.norm_real,Real.norm_of_nonneg (half_pos q.hr).le] at w
  have m : ‖f v‖ ≤ q.B := b.bound v (mem_ball_self q.hr)
  have n : ‖f y‖ ≤ q.B := b.bound y j
  linarith only [m,n,w]


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
