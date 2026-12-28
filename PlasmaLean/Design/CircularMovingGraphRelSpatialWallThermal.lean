/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallNetwork

/-! # Thermal balance and uniqueness of the unloaded wall evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology
open Burn.Operating (Plant)
open scoped NNReal


namespace WallNetwork
variable {ι : Type} [Fintype ι] {n : WallNetwork ι}
    {q T : ι → ℝ → ℝ} (m : n.Dynamics q T)

include m

/-- The time derivative of total sensible energy is the deposited power.
Internal conduction cancels for arbitrary, possibly nonzero loads. -/
theorem Dynamics.energy {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    HasDerivAt (fun s => ∑ i, n.capacity i * T i s) (∑ i, n.area i * q i t) t := by
  have e := n.conservative (fun i => T i t)
  rw [← add_zero (∑ i, n.area i*q i t),← e,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum (A:=fun i s => n.capacity i*T i s)
  intro i _
  have d := (m.law i t ht).const_mul (n.capacity i)
  rwa [mul_div_cancel₀ _ (n.heat i).ne'] at d

/-- Positive capacities and passive links force every solution to remain
uniform when the initial wall is uniform and no particles or waves arrive. -/
theorem Dynamics.unloaded (h : ∀ i t, t ∈ Icc (0:ℝ) 10 → q i t = 0)
    (i : ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) : T i t = 300 := by
  let F (i : ι) (s : ℝ) := (n.capacity i/2)*(T i s - 300)^2
  let E (s : ℝ) := ∑ i, F i s
  have e (s) (hs : s ∈ Icc (0:ℝ) 10) : HasDerivAt E
      (∑ i, (T i s - 300)*n.exchange (fun j => T j s) i) s := by
    apply HasDerivAt.fun_sum (A:=F)
    intro j _
    have d := (((m.law j s hs).sub_const 300).pow 2).const_mul (n.capacity j/2)
    rw [h j s hs,mul_zero,zero_add] at d
    convert d using 1
    norm_num
    field_simp [(n.heat j).ne']
  have a : AntitoneOn E (Icc 0 10) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 10)
      (fun s hs => (e s hs).continuousAt.continuousWithinAt)
      (fun s hs => (e s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    exact (e s (interior_subset hs)).deriv.trans_le (n.dissipative _ _)
  have z : E 0 = 0 := by simp [E,F,m.initial]
  have p : F i t ≤ E t :=
    Finset.single_le_sum (f:=fun i => F i t)
      (fun j _ => mul_nonneg (half_pos (n.heat j)).le (sq_nonneg _)) (Finset.mem_univ i)
  have u := p.trans ((a (by simp) ht ht.1).trans_eq z)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right u (half_pos (n.heat i))) (sq_nonneg _)))

end WallNetwork

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
