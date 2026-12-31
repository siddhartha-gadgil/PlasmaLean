/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSlope

/-! # Compactness of the phase support passes to the strong limit -/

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

theorem support_closed {U : Set Phase} {v : Square}
    (m : MeasurableSet U)
    (w : ∀ η > (0:ℝ), ∃ f : Total, Bound (⇑f - ⇑v) η ∧ ∀ᵐ z ∂ν, z ∉ U → f z = 0) :
    ∀ᵐ z ∂ν, z ∉ U → v z = 0 := by
  have q := (Lp.memLp v).indicator m.compl.nullMeasurableSet
  let g := q.toLp _
  have d : ‖g‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! z
    obtain ⟨f,b,t⟩ := w _ (half_pos z)
    have a : Bound (Uᶜ.indicator ⇑v) (‖g‖/2) := by
      refine Bound.of_square q (half_pos z).le ((integral_mono_ae q.integrable_sq
        b.mem.integrable_sq ?_).trans b.integral)
      filter_upwards [t] with x h
      by_cases j : x ∈ U
      · rw [indicator_of_notMem (show x ∉ Uᶜ from fun a => a j)]
        exact (zero_pow (by norm_num : (2:ℕ) ≠ 0)).trans_le (sq_nonneg _)
      rw [indicator_of_mem (show x ∈ Uᶜ from j),Pi.sub_apply,h j,zero_sub,neg_sq]
    exact (half_lt_self z).not_ge ((size_eq q).symm.trans_le a.le)
  have b : g = 0 := norm_eq_zero.mp d
  have r := q.coeFn_toLp
  change ⇑g =ᵐ[ν] _ at r
  rw [b] at r
  filter_upwards [r,Lp.coeFn_zero ℝ 2 ν] with x h j k
  rw [indicator_of_mem (show x ∈ Uᶜ from k)] at h
  exact h.symm.trans j

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
