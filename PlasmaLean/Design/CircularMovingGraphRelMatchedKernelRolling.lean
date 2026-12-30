/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelCap

/-! # Interior caps from a uniform two-sided ball condition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}

/-- The uniform two-sided ball condition in physical coordinates. -/
structure Rolling (O : Set Space) (R : ℝ) : Prop where
  positive : 0 < R
  nonempty : O.Nonempty
  proper : O ≠ univ
  openSet : IsOpen O
  bounded : Bornology.IsBounded O
  normal : ∀ y ∈ frontier O, ∃ n : Space, ‖n‖ = 1 ∧
    ball (y - R • n) R ⊆ O ∧ ball (y + R • n) R ⊆ Oᶜ

theorem front (a : Rolling O R) (b : x ∉ O) :
    ∃ y ∈ frontier O, infDist x O = dist x y := by
  obtain ⟨y,m,e⟩ := exists_mem_frontier_infDist_compl_eq_dist (show x ∈ Oᶜ from b)
    (by simpa using a.nonempty)
  rw [frontier_compl] at m
  rw [compl_compl] at e
  exact ⟨y,m,e⟩

theorem inward (a : Rolling O R) (p : 0 < r) (u : r ≤ R)
    (h : s ∈ Ioc (0:ℝ) 1) (f : y ∈ frontier O) (e : dist x y ≤ r*(1-s)) :
    Cap O r s x := by
  obtain ⟨n,k,b,_⟩ := a.normal y f
  let t := r*s^2/8
  have w : 0 < t := div_pos (mul_pos p (pow_pos h.1 2)) (by norm_num)
  have l : t ≤ R := by
    have j := mul_le_mul_of_nonneg_left (pow_le_one₀ h.1.le h.2 (n:=2)) p.le
    unfold t
    linarith
  refine ⟨y - t • n,?_,?_⟩
  · intro z m
    apply b
    rw [mem_ball]
    have j : dist (y-t • n) (y-R • n) = R-t := by
      rw [dist_eq_norm,show y-t • n-(y-R • n) = (R-t) • n by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l),k,mul_one]
    apply (dist_triangle z (y-t • n) (y-R • n)).trans_lt
    rw [j]
    unfold t at w ⊢
    linarith only [w,mem_closedBall.mp m]
  apply (dist_triangle x y _).trans
  apply add_le_add e
  rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos w,k,mul_one]

theorem cap (a : Rolling O R) (p : 0 < r) (u : r ≤ R)
    (h : s ∈ Ioc (0:ℝ) (1/2)) (e : infDist x O ≤ r*(1-s)) : Cap O r s x := by
  have i : s ∈ Ioc (0:ℝ) 1 := ⟨h.1,by linarith [h.2]⟩
  by_cases m : x ∈ O
  · obtain ⟨y,f,j⟩ := exists_mem_frontier_infDist_compl_eq_dist m a.proper
    rcases le_or_gt (dist x y) (r*(1-s)) with b|b
    · exact inward a p u i f b
    refine ⟨x,?_,?_⟩
    · intro z hz
      apply ball_infDist_compl_subset
      rw [mem_ball,j]
      have d := mul_le_mul_of_nonneg_left (pow_le_one₀ i.1.le i.2 (n:=2)) p.le
      have l := mul_le_mul_of_nonneg_left h.2 p.le
      linarith only [mem_closedBall.mp hz,b,d,l,p]
    rw [dist_self]
    exact add_nonneg (mul_nonneg p.le (sub_nonneg.mpr i.2)) (by positivity)
  obtain ⟨y,f,j⟩ := front a m
  exact inward a p u i f (j ▸ e)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
