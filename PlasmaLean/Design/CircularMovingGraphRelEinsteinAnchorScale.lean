/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorReturn

/-! # A scaling obstruction from the twist in the uncorrected Newton plan -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open KAMCost

theorem twist (p : Newton.Scale) (h : p.m ≤ p.M) :
    1.24e13 * p.M ≤ p.K := by
  obtain ⟨g,l⟩ := divisor_floor p
  have b : 3538944 ≤ Newton.Scale.Cβ p.γ p.M p.m := by
    rw [Newton.Scale.Cβ,le_div_iff₀ p.hm,Newton.Scale.Cr]
    linarith only [mul_le_mul_of_nonneg_left l p.hM,h]
  have d : 14155776*p.M ≤ Newton.Scale.C₂ p.γ p.M p.m / p.γ := by
    rw [le_div_iff₀ p.hp,Newton.Scale.C₂,Newton.Scale.Cr]
    linarith only [mul_le_mul_of_nonneg_left l p.hM,
      mul_le_mul_of_nonneg_right b p.hM,mul_le_mul_of_nonneg_left g p.hM]
  unfold Newton.Scale.K Newton.Scale.C
  linarith only [d,b,l,p.hM]

variable {q : Plan} {ξ : ℝ}

theorem rate {u : Setup q} (h : u.Tube ξ) (w : Newton.Allowed q ξ) :
    1e23 * q.M ≤ q.A := by
  let p := q.scale w.hw 0
  have a := (tube_constants h).1
  have k := twist_floor p (tube_constants h).2
  have f := twist p (tube_constants h).2
  have j : 7 ≤ amp p q.L := by
    unfold amp
    linarith only [a,one_le_pow₀ a (n:=2),abs_nonneg p.ω]
  let z := amp p q.L * p.K
  have l : 74317824 ≤ z :=
    (by norm_num : (74317824:ℝ) ≤ 7*10616832).trans
      (mul_le_mul j k (by norm_num) (by linarith only [j]))
  have v : 8.68e13*q.M ≤ z := by
    change 1.24e13*q.M ≤ _ at f
    rw [show 8.68e13*q.M = 7*(1.24e13*q.M) by ring]
    exact mul_le_mul j f (mul_nonneg (by norm_num) q.hM) (by linarith only [j])
  have y := winding_bound h
  have r := q.hr
  have low : 1e23*q.M ≤ 8*q.r*(z/q.r)^2 := by
    have e : 74317824*(8.68e13*q.M) ≤ z*z :=
      mul_le_mul l v (mul_nonneg (by norm_num) q.hM) (by linarith only [l])
    rw [div_pow]
    field_simp
    linarith only [e,q.hM,mul_le_mul_of_nonneg_right q.cap q.hM]
  refine le_trans low (le_trans ?_ w.rate)
  change 8*q.r*(z/q.r)^2 ≤ 2*(3*p.K + 16*q.B*(z/q.r)^2)
  linarith only [k,mul_le_mul_of_nonneg_right y (sq_nonneg (z/q.r))]

theorem cap {u : Setup q} (h : u.Tube ξ) (w : Newton.Allowed q ξ) :
    2e23 * q.M * q.e ≤ 1 := by
  have r := rate h w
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


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
