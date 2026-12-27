/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelSum

/-! # The certified Gaussian means and moments on the relative-energy axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Totals Box out out_nn out_eq)

/-- The sign change occurs at exactly node 1552. To bound an upper sample
times a negative energy offset one needs a lower bound on that same sample. -/
theorem signed_node {i : ℕ} {p : Box} {w k x : ℝ}
    (a : w ∈ Icc (out p.w) (out p.z)) (b : k ∈ Icc (out p.l) (out p.u))
    (e : x ≤ right i) :
    w*(k*(x-48.5)) ≤ ((packet i p).above - ((packet i p).below:ℝ))/(32*10^20) := by
  have hw := (out_nn _).trans a.1
  have hk := (out_nn _).trans b.1
  rw [← mul_assoc w k]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub e le_rfl)
    (mul_nonneg hw hk)) ?_
  rcases le_total 1552 (i+1) with hi | hi
  · have h : 0 ≤ right i-48.5 := by
      have r : 1552 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast hi
      unfold right node
      linarith only [r]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul a.2 b.2 hk (hw.trans a.2)) h) ?_
    simp only [packet,out_eq,right,node,Nat.sub_eq_zero_of_le hi,Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · have h : right i-48.5 ≤ 0 := by
      have r : ((i+1:ℕ):ℝ) ≤ 1552 := by exact_mod_cast hi
      unfold right node
      linarith only [r]
    refine le_trans (mul_le_mul_of_nonpos_right (mul_le_mul a.1 b.1 (out_nn _) hw) h) ?_
    simp only [packet,out_eq,right,node,Nat.sub_eq_zero_of_le hi,Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact le_of_eq (by ring)

/-- The same certificate controls all five one-dimensional integrands,
uniformly on the calibrated temperature interval. -/
theorem ordinates {i : ℕ} {p : Box} {θ x : ℝ} (g : i ∈ grid) (ok : check i p = true)
    (ht : θ ∈ Icc (15:ℝ) 15.01) (hx : x ∈ panel i) :
    let w := gammaWeight (x/θ)/θ
    let t := packet i p
    (t.low:ℝ)/10^20 ≤ w*lower i ∧
    w*upper i ≤ (t.high:ℝ)/10^20 ∧
    w*(upper i)^2 ≤ (t.sq:ℝ)/10^30 ∧
    w*(upper i*(x+3*θ/2)) ≤ (t.fuel:ℝ)/(800*10^20) ∧
    w*(upper i*(x-48.5)) ≤ ((t.above:ℝ)-t.below)/(32*10^20) := by
  obtain ⟨l,u,_,h⟩ := check_sound g ok
  have a := h θ ht x ⟨hx.1,hx.2.le⟩
  have b := panel_order g
  have nn := b.1.trans b.2
  have wn := (out_nn _).trans a.1
  have cost : 0 ≤ x+3*θ/2 := by linarith only [(panel_subset g hx).1,ht.1]
  have price : x+3*θ/2 ≤ right i+3*15.01/2 := by linarith only [hx.2,ht.2]
  refine ⟨?_,?_,?_,?_,signed_node a ⟨l.trans b.2,u⟩ hx.2.le⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul a.1 l (out_nn _) wn)
    simp only [packet,out_eq,Nat.cast_mul]
    ring
  · refine le_trans (mul_le_mul a.2 u nn (out_nn _)) (le_of_eq ?_)
    simp only [packet,out_eq,Nat.cast_mul]
    ring
  · refine le_trans (mul_le_mul a.2 (pow_le_pow_left₀ nn u 2) (sq_nonneg _) (out_nn _))
      (le_of_eq ?_)
    simp only [packet,out_eq,Nat.cast_mul,Nat.cast_pow]
    ring
  · refine le_trans (mul_le_mul a.2 (mul_le_mul u price cost (out_nn _))
      (mul_nonneg nn cost) (out_nn _)) (le_of_eq ?_)
    simp only [packet,out_eq,right,node,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring

/-- Numerical Gaussian bounds on the relative-energy axis. The fourth
integrand has already averaged out the independent centre energy. -/
theorem averages {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) :
    2.550009 < average θ (step lower) ∧
    average θ (step upper) < 2.606081 ∧
    average θ (fun x => (step upper x)^2) < 25.51 ∧
    average θ (fun x => step upper x*(x+3*θ/2)) < 180.675 ∧
    average θ (fun x => step upper x*(x-48.5)) < -3.97 := by
  obtain ⟨_,b,h,s⟩ := covered
  have pt : 0 < θ := by linarith only [ht.1]
  have o (j : ℕ) (g : j ∈ grid) (x : ℝ) (hx : x ∈ panel j) :=
    ordinates g (h j g) ht hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine lt_of_lt_of_le ?_ (le_panel pt lower (fun y _ => y)
      (fun _ => continuous_const) (fun _ => rfl)
      (fun j => (packet j (b j)).low/10^20)
      fun j g x hx => (o j g x hx).1)
    rw [grid,← Finset.sum_div,← Nat.cast_sum,s Totals.low (fun _ _ => rfl)]
    norm_num [integrated]
  · refine lt_of_le_of_lt (panel_le pt upper (fun y _ => y)
      (fun _ => continuous_const) (fun _ => rfl)
      (fun j => (packet j (b j)).high/10^20)
      fun j g x hx => (o j g x hx).2.1) ?_
    rw [grid,← Finset.sum_div,← Nat.cast_sum,s Totals.high (fun _ _ => rfl)]
    norm_num [integrated]
  · refine lt_of_le_of_lt (panel_le pt upper (fun y _ => y^2)
      (fun _ => continuous_const) (fun _ => by norm_num)
      (fun j => (packet j (b j)).sq/10^30)
      fun j g x hx => (o j g x hx).2.2.1) ?_
    rw [grid,← Finset.sum_div,← Nat.cast_sum,s Totals.sq (fun _ _ => rfl)]
    norm_num [integrated]
  · refine lt_of_le_of_lt (panel_le pt upper (fun y x => y*(x+3*θ/2))
      (fun _ => by fun_prop) (fun _ => zero_mul _)
      (fun j => (packet j (b j)).fuel/(800*10^20))
      fun j g x hx => (o j g x hx).2.2.2.1) ?_
    rw [grid,← Finset.sum_div,← Nat.cast_sum,s Totals.fuel (fun _ _ => rfl)]
    norm_num [integrated]
  · refine lt_of_le_of_lt (panel_le pt upper (fun y x => y*(x-48.5))
      (fun _ => by fun_prop) (fun _ => zero_mul _)
      (fun j => ((packet j (b j)).above-((packet j (b j)).below:ℝ))/(32*10^20))
      fun j g x hx => (o j g x hx).2.2.2.2) ?_
    rw [grid,← Finset.sum_div,Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
      s Totals.above (fun _ _ => rfl),s Totals.below (fun _ _ => rfl)]
    norm_num [integrated]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
