/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDevice

/-! # A fixed count cannot reproduce the proportional-energy source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

variable (c : Control) {τ : ℝ}

/-- The measured initial consumption of the electron pressure
moment is strict for every allowed calibration. -/
theorem pressure_drop : c.G 0 < 0 := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) 10 := by norm_num
  obtain ⟨_,a,_,_,b,_⟩ := c.r.bounds 0 h
  rw [Control.G,Control.transfer,c.s.zf,c.s.zw]
  linarith only [a,b,(c.r.intensity 0 h).1]

theorem pressure_moves (h : 0 < τ) : ∃ t ∈ Icc 0 τ, c.u t ≠ c.u 0 := by
  by_contra! y
  have d := uniqueDiffOn_Icc h 0 (left_mem_Icc.mpr h.le)
  have q : HasDerivWithinAt c.u 0 (Icc 0 τ) 0 :=
    (hasDerivAt_const 0 (c.u 0)).hasDerivWithinAt.congr y rfl
  have z := ((c.du (t := 0) (by norm_num)).hasDerivWithinAt.derivWithin d).symm.trans
    (q.derivWithin d)
  exact (pressure_drop c).ne z

theorem pressure_midpoint (h : τ ∈ Ioc 0 10) :
    ∃ t ∈ Icc 0 τ, ∃ y ∈ Icc 0 τ, c.u t ≠ c.u 0 ∧ c.u y = (c.u 0 + c.u t)/2 := by
  obtain ⟨t,ht,n⟩ := pressure_moves c h.1
  have a : uIcc 0 t ⊆ Icc 0 τ := uIcc_subset_Icc (left_mem_Icc.mpr h.1.le) ht
  have w : ContinuousOn c.u (uIcc 0 t) := fun _ j =>
    (c.du (Icc_subset_Icc_right h.2 (a j))).continuousAt.continuousWithinAt
  have v : (c.u 0 + c.u t)/2 ∈ uIcc (c.u 0) (c.u t) := by
    rw [mem_uIcc]
    rcases le_total (c.u 0) (c.u t) with l|l
    · left; constructor <;> linarith only [l]
    right; constructor <;> linarith only [l]
  obtain ⟨y,j,p⟩ := intermediate_value_uIcc w v
  exact ⟨t,ht,y,a j,n,p⟩

theorem variation (t : ℝ) :
    c.k t-c.k 0 = c.slope*(c.u t-c.u 0) ∧
    response c t-response c 0 = coefficient epsVac*(3*c.slope+2)/mass^2*(c.u t-c.u 0) ∧
    gross c t-gross c 0 = contrast c/18*(c.u t-c.u 0) := by
  change _ ∧ _ ∧ _ = coefficient epsVac *
    (c.p.high.mean (properSq (restEnergy Bosch.electron)) -
     c.p.low.mean (properSq (restEnergy Bosch.electron))) / 18 * _
  unfold response gross Control.k Control.slope mix
  dsimp only
  constructor
  · ring
  constructor <;> ring

private theorem convex_gap {u v w f g j a b e χ N : ℝ}
    (p : 0 < χ) (h : v ≠ u) (k : g ≠ f)
    (m : w = (u+v)/2) (l : j = (f+g)/2) (r : e = (a+b)/2)
    (x : N*a = χ*u*f) (y : N*b = χ*v*g) (z : N*e = χ*w*j) : False := by
  rw [m,l,r] at z
  have q : χ*(v-u)*(g-f) = 0 := by linarith only [x,y,z]
  exact mul_ne_zero (mul_ne_zero p.ne' (sub_ne_zero.mpr h)) (sub_ne_zero.mpr k) q

theorem mismatch (h : τ ∈ Ioc 0 10) {χ : ℝ} (p : 0 < χ) (N : ℝ) :
    ∃ t ∈ Icc 0 τ, N * gross c t ≠ χ * c.k t * response c t := by
  by_contra! y
  obtain ⟨t,ht,v,hv,n,m⟩ := pressure_midpoint c h
  obtain ⟨j,k,l⟩ := variation c t
  obtain ⟨j',k',l'⟩ := variation c v
  have a : 0 < c.slope := lt_trans (by norm_num) c.p.slope.1
  have d : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  have b : 0 < coefficient epsVac*(3*c.slope+2)/mass^2 := by have o := mass_pos; positivity
  have r : c.k t ≠ c.k 0 := sub_ne_zero.mp (j ▸ mul_ne_zero a.ne' (sub_ne_zero.mpr n))
  have q : response c t ≠ response c 0 := sub_ne_zero.mp
    (k ▸ mul_ne_zero b.ne' (sub_ne_zero.mpr n))
  rw [m] at j' k' l'
  exact convex_gap p r q (by linarith only [j,j']) (by linarith only [k,k'])
    (by linarith only [l,l']) (y _ (left_mem_Icc.mpr h.1.le)) (y _ ht) (y _ hv)

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
