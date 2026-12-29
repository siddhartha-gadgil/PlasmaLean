/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayAtoms

/-! # A twelve-term formula for transporting compact loads -/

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


abbrev Entry := Vertex × Fin 3

def component (f : Space → Space) (k : Entry) (y : Space) :=
  barycentric y k.1 * f y k.2

def coefficient (f : Space → Space) (k : Entry) := ∫ y, component f k y

theorem move_sum (ψ : Space → ℝ) (f : Space → Space) (b y : Space) :
    move ψ f b y = ∑ k : Entry, component f k y • atom ψ (site k.1) (coordVec k.2) b := by
  rw [Fintype.sum_prod_type]
  have e (j : Vertex) (i : Fin 3) :
      component f (j,i) y • atom ψ (site j) (coordVec i) b =
        (barycentric y j * (-scalar ψ (site j) b)) • (f y i • coordVec i) := by
    unfold component atom
    simp only [smul_smul]
    rw [mul_right_comm]
  simp_rw [e,← Finset.smul_sum,expand]
  rw [← Finset.sum_smul,affine_scalar]
  rfl

variable {f : Space → Space} {ψ φ : Space → ℝ} {K : Set Space}

theorem barycentric_continuous (j : Vertex) :
    Continuous (fun y => barycentric y j) := by
  cases j <;> simp only [barycentric] <;> fun_prop

theorem component_integrable (h : Load f) (k : Entry) : Integrable (component f k) := by
  have d : Continuous (fun y => f y k.2) := by have := h.smooth.continuous; fun_prop
  refine ((barycentric_continuous k.1).mul d).integrable_of_hasCompactSupport ?_
  refine hasCompactSupport_of_vanish h.compact.isCompact (fun y hy => ?_)
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem deposit_sum (ψ : Space → ℝ) (h : Load f) (b : Space) :
    deposit ψ f b =
      ∑ k : Entry, coefficient f k • atom ψ (site k.1) (coordVec k.2) b := by
  unfold deposit
  simp_rw [move_sum]
  rw [integral_finsetSum _ (fun i _ => (component_integrable h i).smul_const _)]
  simp_rw [integral_smul_const]
  rfl

theorem exchange_sum (ψ φ : Space → ℝ) (h : Load f) (b : Space) :
    deposit ψ f b - deposit φ f b =
      ∑ k : Entry, coefficient f k • exchange ψ φ (site k.1) (coordVec k.2) b := by
  simp only [deposit_sum _ h,exchange,smul_sub,Finset.sum_sub_distrib]

theorem coefficient_bound (c : IsCompact K) (k : Entry) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Space → Space, Load f → tsupport f ⊆ K →
      ‖coefficient f k‖ ≤ B * ∫ y in K, ‖f y‖ := by
  obtain ⟨b,u⟩ := c.exists_bound_of_continuousOn (barycentric_continuous k.1).continuousOn
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro f h s
  have eq : (∫ y in K, component f k y) = coefficient f k :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have off : y ∉ tsupport f := fun r => hy (s r)
      simp [component,image_eq_zero_of_notMem_tsupport off]
  rw [← eq,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine setIntegral_mono_on (component_integrable h k).norm.integrableOn
    (h.integrable.norm.const_mul _).integrableOn c.measurableSet ?_
  intro y hy
  rw [component,norm_mul]
  exact mul_le_mul ((u y hy).trans (le_max_right _ _)) (PiLp.norm_apply_le _ _)
    (norm_nonneg _) (le_max_left _ _)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
