/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMScale

/-! # A lower bound for the quadratic Newton majorant -/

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

variable {q : Plan} {ξ : ℝ}

theorem rate_floor {u : Newton.Setup q} (h : u.Tube ξ) (w : Newton.Allowed q ξ) :
    8.8e16 ≤ q.A := by
  let p := q.scale w.hw 0
  have a := (tube_constants h).1
  have k := twist_floor p (tube_constants h).2
  have j : 7 ≤ amp p q.L := by
    unfold amp
    linarith only [a,one_le_pow₀ a (n:=2),abs_nonneg p.ω]
  have l : 74317824 ≤ amp p q.L * p.K :=
    (by norm_num : (74317824:ℝ) ≤ 7*10616832).trans
      (mul_le_mul j k (by norm_num) (by linarith only [j]))
  have y := winding_bound h
  have r := q.hr
  let z := amp p q.L * p.K
  have low : 8.8e16 ≤ 8*q.r*(z/q.r)^2 := by
    rw [div_pow]
    have e := pow_le_pow_left₀ (by norm_num) l 2
    change (74317824:ℝ)^2 ≤ z^2 at e
    field_simp
    linarith only [e,q.cap]
  refine le_trans low (le_trans ?_ w.rate)
  change 8*q.r*(z/q.r)^2 ≤ 2*(3*p.K + 16*q.B*(z/q.r)^2)
  linarith only [k,mul_le_mul_of_nonneg_right y (sq_nonneg (z/q.r))]

/-- Combine the upper and lower estimates for the very first
quadratic iterate. No estimate on later Newton behaviour enters. -/
theorem launch_cap (r : 8.8e16 ≤ q.A) : 1.76e17 * q.e ≤ 1 := by
  let b := q.run.budget
  have e : 0 ≤ q.e := q.run.initial ▸ b.hn 0
  rcases e.eq_or_lt with z|p
  · rw [← z]; norm_num
  have step := q.run.next 0
  have g : q.A * q.e^2 ≤ b.e 1 := by
    rw [q.run.initial,div_le_iff₀ (pow_pos (q.run.pos 0) _)] at step
    exact step.trans (mul_le_of_le_one_right (b.hn 1)
      (pow_le_one₀ (q.run.pos 0).le (q.run.unit 0)))
  have y := b.step 0
  change b.e 1 ≤ b.A * b.B^0 * b.e 0^2 at y
  have d : b.e 0 = q.e := q.run.initial
  rw [pow_zero,mul_one,d] at y
  have l := le_of_mul_le_mul_right (g.trans y) (sq_pos_of_pos p)
  have n := mul_le_mul_of_nonneg_right (l.trans (le_mul_of_one_le_right b.ha.le b.hb)) p.le
  have v := b.small
  rw [d] at v
  linarith only [n,v,mul_le_mul_of_nonneg_right r p.le]


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
