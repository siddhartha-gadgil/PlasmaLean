/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInterior

/-! # Changing from reference coordinates to the physical vessel -/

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
variable {r R L a b M : ℝ}
variable {I O : Set Space} {x y : Space} {μ : Measure Space} {V : Space → Space}

/-- The spatial part of the dilation is `x=L • y`. A reference set is
therefore pulled back by `x ↦ L⁻¹ • x`. -/
def expand (L : ℝ) (O : Set Space) : Set Space := (L⁻¹ • ·) ⁻¹' O

theorem expand_mem (h : 0 < L) : L • x ∈ expand L O ↔ x ∈ O := by
  simp [expand,inv_smul_smul₀ h.ne']

theorem expand_closure (h : 0 < L) (O : Set Space) :
    closure (expand L O) = expand L (closure O) :=
  ((Homeomorph.smulOfNeZero _ (inv_ne_zero h.ne')).preimage_closure O).symm

theorem expand_frontier (h : 0 < L) (O : Set Space) :
    frontier (expand L O) = expand L (frontier O) :=
  ((Homeomorph.smulOfNeZero _ (inv_ne_zero h.ne')).preimage_frontier O).symm

theorem expand_bounded (h : 0 < L) (b : Bornology.IsBounded O) :
    Bornology.IsBounded (expand L O) := by
  apply ((b.isCompact_closure.image (show Continuous (fun x : Space => L • x) by
    fun_prop)).isBounded).subset
  exact fun x hx => ⟨L⁻¹ • x,subset_closure hx,smul_inv_smul₀ h.ne' x⟩

theorem dist_expand (h : 0 < L) (x y : Space) :
    dist (L • x) (L • y) = L*dist x y := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h,dist_eq_norm]

theorem dist_shrink (h : 0 < L) (x y : Space) :
    dist (L⁻¹ • x) (L⁻¹ • y) = dist x y / L := by
  rw [dist_expand (inv_pos.mpr h),div_eq_mul_inv,mul_comm]

theorem expand_ball (h : 0 < L) (x : Space) (r : ℝ) :
    expand L (ball (L⁻¹ • x) r) = ball x (L*r) := by
  ext y
  change dist (L⁻¹ • y) (L⁻¹ • x) < r ↔ dist y x < L*r
  rw [dist_shrink h,div_lt_iff₀ h,mul_comm]

theorem Rolling.expand (h : 0 < L) (z : Rolling O R) :
    Rolling (Mollifier.expand L O) (L*R) := by
  refine ⟨mul_pos h z.positive,?_,?_,z.openSet.preimage (by fun_prop),
    expand_bounded h z.bounded,?_⟩
  · obtain ⟨y,i⟩ := z.nonempty
    exact ⟨L • y,(expand_mem h).mpr i⟩
  · intro e
    exact z.proper (eq_univ_of_forall fun y => (expand_mem h (x:=y)).mp
      (by rw [e]; exact mem_univ _))
  intro y hy
  rw [expand_frontier h] at hy
  obtain ⟨n,k,b,c⟩ := z.normal _ hy
  refine ⟨n,k,?_,?_⟩
  · have e : L⁻¹ • (y - (L*R) • n) = L⁻¹ • y - R • n := by
      rw [smul_sub,mul_smul,inv_smul_smul₀ h.ne']
    rw [← expand_ball h,e]
    exact preimage_mono b
  have e : L⁻¹ • (y + (L*R) • n) = L⁻¹ • y + R • n := by
    rw [smul_add,mul_smul,inv_smul_smul₀ h.ne']
  rw [← expand_ball h,e]
  exact preimage_mono c

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
