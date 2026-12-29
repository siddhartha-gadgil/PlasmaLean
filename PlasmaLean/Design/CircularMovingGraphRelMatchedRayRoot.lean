/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayTransfer

/-! # Uniform stress for the remaining force at the common interior ball -/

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


variable {ψ : Space → ℝ} {f : Space → Space} {K U W : Set Space} {N : ℝ}

def rootStress (ψ : Space → ℝ) (h : Balanced f) : MatrixField :=
  fun z => ψ z • symmetricMap (moment f) h.torque

theorem root_solves (a : Anchor ψ) (h : Balanced f) :
    Solves (rootStress ψ h) (deposit ψ f) where
  smooth v := a.smooth.smul contDiff_const
  symmetric z v w := by
    change ⟪ψ z • moment f v,w⟫ = ⟪v,ψ z • moment f w⟫
    rw [real_inner_smul_left,real_inner_smul_right,h.torque]
  div z v := by
    change fieldDiv (fun x => ψ x • moment f v) z = _
    have e : fieldDiv (fun _ => moment f v) z = 0 := by simp [fieldDiv,divOp]
    rw [fieldDiv_smul (a.smooth.differentiable (by simp) z)
      (differentiableAt_const _),e,mul_zero]
    unfold along
    simpa using (start_value ψ h v z).symm.trans (initial_deposit a h.load v z)

theorem moment_bound (c : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Space → Space, Balanced f → tsupport f ⊆ K →
      ∀ v : Space, ‖v‖ ≤ 1 → ‖moment f v‖ ≤ B * ∫ y in K, ‖f y‖ := by
  obtain ⟨b,u⟩ := c.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro f h s v hv
  have eq : (∫ y in K, ⟪f y,v⟫ • y) = moment f v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have off : y ∉ tsupport f := fun r => hy (s r)
      simp [image_eq_zero_of_notMem_tsupport off]
  rw [← eq,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine setIntegral_mono_on (h.moment_integrable v).norm.integrableOn
    (h.integrable.norm.const_mul _).integrableOn c.measurableSet ?_
  intro y hy
  rw [norm_smul,mul_comm]
  exact mul_le_mul ((u y hy).trans (le_max_right _ _))
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    (norm_nonneg _) (le_max_left _ _)

theorem root_relative (w : U ⊆ W) (a : Anchor ψ) (s : tsupport ψ ⊆ U)
    (c : IsCompact K) (n : 0 ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : Space → ℝ, (∀ z, 0 ≤ θ z) → (∀ z ∈ U, θ z = 1) →
      ∀ r ∈ Icc (0:ℝ) 1, ∀ f : Space → Space, Balanced f → tsupport f ⊆ K →
      (∫ y in K, ‖f y‖) ≤ N*r → Relative W θ r B (deposit ψ f) := by
  obtain ⟨A,p,l⟩ := first_bound a.smooth a.compact
  obtain ⟨B,q,u⟩ := moment_bound c
  refine ⟨A*(B*N),by positivity,?_⟩
  intro θ e m r hr f h d g
  refine ⟨rootStress ψ h,root_solves a h,fun x hx => ?_,?_⟩
  · simp [rootStress,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from
      fun i => hx (w (s i)))]
  intro z v hv
  have y : ‖moment f v‖ ≤ B*N*r := (u f h d v hv).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left g q)
  have r₀ := hr.1
  change ‖ψ z • moment f v‖ ≤ _ ∧ ‖fderiv ℝ (fun x => ψ x • moment f v) z‖ ≤ _
  rw [norm_smul,((a.smooth.differentiable (by simp) z).hasFDerivAt.smul_const
    (moment f v)).fderiv,ContinuousLinearMap.norm_smulRight_apply]
  refine ⟨?_,mul_le_mul (l z).2 (y.trans (mul_le_of_le_one_right (by positivity) hr.2))
    (norm_nonneg _) p⟩
  by_cases b : z ∈ tsupport ψ
  · rw [m z (s b),mul_one,mul_assoc A]
    exact mul_le_mul (l z).1 y (norm_nonneg _) p
  · rw [image_eq_zero_of_notMem_tsupport b,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) (e z)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
