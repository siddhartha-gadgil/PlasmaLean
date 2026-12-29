/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayComponents

/-! # Fixed compact solutions are uniformly bounded through first order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {U W : Set Space} {f : Space → Space} {θ : Space → ℝ} {r C D : ℝ}
  {S : MatrixField}

theorem global_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (d : Continuous g) (c : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨b,k⟩ := c.isCompact.exists_bound_of_continuousOn d.continuousOn
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro x
  by_cases m : x ∈ tsupport g
  · exact (k x m).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport m,norm_zero]
    exact le_max_left _ _

theorem first_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (d : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B ∧ ‖fderiv ℝ g x‖ ≤ B := by
  obtain ⟨a,u,l⟩ := global_bound d.continuous c
  obtain ⟨b,_,r⟩ := global_bound (d.continuous_fderiv (by simp)) (c.fderiv ℝ)
  exact ⟨max a b,u.trans (le_max_left _ _),fun x =>
    ⟨(l x).trans (le_max_left _ _),(r x).trans (le_max_right _ _)⟩⟩

theorem Solves.first (a : Solves S f) (c : HasCompactSupport S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v : Space, ‖v‖ ≤ 1 →
      ‖S x v‖ ≤ B ∧ ‖fderiv ℝ (fun y => S y v) x‖ ≤ B := by
  let L := fun x => (S x).toContinuousLinearMap
  have d : ContDiff ℝ ∞ L := contDiff_clm_apply_iff.mpr a.smooth
  have k : HasCompactSupport L :=
    hasCompactSupport_of_vanish c.isCompact (fun x hx => by
      ext v
      simp [L,image_eq_zero_of_notMem_tsupport hx])
  obtain ⟨B,n,m⟩ := first_bound d k
  refine ⟨B,n,?_⟩
  intro x v hv
  have le : B*‖v‖ ≤ B := mul_le_of_le_one_right n hv
  exact ⟨((L x).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (m x).1 (norm_nonneg _)).trans le),
    (applied_const (d.differentiable (by simp) x) v).trans
      ((mul_le_mul_of_nonneg_right (m x).2 (norm_nonneg _)).trans le)⟩

/-- A fixed solution in the filled gas region can be scaled by any
coefficient of size at most D r. -/
theorem Resolves.relative (h : Resolves U f) (w : U ⊆ W) (p : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : Space → ℝ, (∀ z, 0 ≤ θ z) → (∀ z ∈ U, θ z = 1) →
      ∀ r ∈ Icc (0:ℝ) 1, ∀ c : ℝ, ‖c‖ ≤ D*r →
        Relative W θ r B (fun z => c • f z) := by
  obtain ⟨S,K,a,k,s,e⟩ := h
  obtain ⟨A,n,t⟩ := a.first (HasCompactSupport.intro k e)
  refine ⟨D*A,mul_nonneg p n,?_⟩
  intro θ q u r pr c l
  refine ⟨c • S,a.smul c,fun x hx => ?_,?_⟩
  · rw [Pi.smul_apply,e x (fun m => hx (w (s m))),smul_zero]
  intro x v hv
  obtain ⟨b,d⟩ := t x v hv
  have y : ‖c‖ ≤ D := l.trans (mul_le_of_le_one_right p pr.2)
  simp only [Pi.smul_apply,LinearMap.smul_apply,
    (((a.smooth v).differentiable (by simp) x).hasFDerivAt.fun_const_smul c).fderiv,norm_smul]
  refine ⟨?_,mul_le_mul y d (norm_nonneg _) p⟩
  by_cases m : x ∈ K
  · rw [u x (s m),mul_one,mul_right_comm]
    exact mul_le_mul l b (norm_nonneg _) (mul_nonneg p pr.1)
  · rw [e x m,LinearMap.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg p n) pr.1) (q x)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
