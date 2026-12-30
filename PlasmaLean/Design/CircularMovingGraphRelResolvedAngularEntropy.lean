/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBound

/-! # The exact quadratic entropy and its L² dual cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {A B : ℝ}


variable {L : ℝ≥0} {y v : Total}

theorem entropy_square (a : ∀ᵐ z ∂ν, |y z| ≤ L) :
    MemLp (⇑y) 2 ν ∧ massFunctional ((Entropy.quadratic L).lift y) = size (⇑y)^2 := by
  let b := Entropy.quadratic L
  have u : ⇑(b.lift y) =ᵐ[ν] fun z => y z ^ 2 := by
    filter_upwards [a,b.lift_ae y] with z h e
    exact e.trans (Entropy.quadratic_val L _ h)
  have m : MemLp (⇑y) 2 ν :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable y)).mpr
      ((L1.integrable_coeFn _).congr u)
  exact ⟨m,(mass_eq _).trans ((integral_congr_ae u).trans (square_integral m).symm)⟩

theorem entropy_source (a : ∀ᵐ z ∂ν, |y z| ≤ L) (h : Bound (⇑v) B) :
    massFunctional ((Entropy.quadratic L).term y v) ≤ 2 * size (⇑y)*B := by
  let b := Entropy.quadratic L
  have m := (entropy_square a).1
  let u := m.toLp _
  let w := h.mem.toLp _
  have i : massFunctional (b.term y v) = 2 * ⟪u,w⟫ := by
    rw [mass_eq,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [a,b.term_ae y v,m.coeFn_toLp,h.mem.coeFn_toLp] with z h e c d
    have j : b.grad (y z) = 2*y z := by
      change 2*max (-L:ℝ) (min L (y z)) = _
      rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
    change u z = _ at c
    change w z = _ at d
    rw [e,j,c,d,Real.inner_apply]
    ring
  rw [i,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans ?_) (by norm_num)
  rw [size_eq m]
  exact mul_le_mul_of_nonneg_left ((size_eq h.mem).symm.trans_le h.le) (norm_nonneg _)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
