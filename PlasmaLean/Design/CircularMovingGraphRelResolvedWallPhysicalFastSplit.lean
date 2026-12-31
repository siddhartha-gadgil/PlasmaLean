/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEntropy

/-! # Exact dual accounting in the presence of a first angular harmonic -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {A : ℝ≥0} {y v : Total} {B C : ℝ} {F : Phase → ℝ}

/-- Keep the dipole paired with the signed discrepancy. Bounding it by
the Cauchy inequality would destroy the angular small parameter. -/
theorem dual_split (a : ∀ᵐ z ∂ν, |y z| ≤ A) (g : Bound F C)
    (h : Bound (⇑v - F) B) :
    let u := (entropy_square a).1.toLp _
    massFunctional ((Entropy.quadratic A).term y v) ≤
      2 * size (⇑y) * B + 2 * ⟪g.mem.toLp _,u⟫ := by
  intro u
  let b := Entropy.quadratic A
  let w := h.mem.toLp _
  let j := g.mem.toLp _
  have i : massFunctional (b.term y v) = 2 * ⟪w+j,u⟫ := by
    rw [mass_eq,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [a,b.term_ae y v,(entropy_square a).1.coeFn_toLp,h.mem.coeFn_toLp,
      g.mem.coeFn_toLp,Lp.coeFn_add w j] with z h e c d f l
    have h₀ : b.grad (y z) = 2*y z := by
      change 2*max (-A:ℝ) (min A (y z)) = _
      rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
    change u z = _ at c
    change w z = _ at d
    change j z = _ at f
    rw [e,h₀,c,l,Pi.add_apply,d,Pi.sub_apply,f,Real.inner_apply]
    ring
  rw [i,inner_add_left,mul_add]
  apply add_le_add_left
  rw [real_inner_comm,mul_assoc,size_eq (entropy_square a).1]
  refine mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left ((size_eq h.mem).symm.trans_le h.le) (norm_nonneg _)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
