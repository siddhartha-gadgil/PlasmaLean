/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceLocal

/-! # Splitting the physical current across the two collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}



namespace Profiles
variable (P : Profiles J)
include P

theorem weight_inner :
    u.weight =ᵐ[areaMeasure (innerFace v)] jump u.f P.P P.Q := by
  filter_upwards [u.first.support] with x h
  have k := frontier_subset_closure h
  have i : x ∉ inside v := fun t => h.2
    (mem_interior_iff_mem_nhds.mpr (v.v.dom.oi.mem_nhds t))
  have j : x ∈ closure (outsideRegion v) \ inside v :=
    ⟨subset_closure (v.v.nested k),i⟩
  rw [Traces.weight,twoJumps,piecewise_eq_of_mem _ _ _ h,jump,jump,
    P.core k,P.shell j,u.extension.core k,u.extension.shell j]
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]

theorem weight_outer :
    u.weight =ᵐ[areaMeasure (outerFace v)] jump u.g P.Q P.E := by
  filter_upwards [u.last.support] with x h
  have k := frontier_subset_closure h
  have i : x ∉ closure (inside v) := fun t => h.2
    (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (v.v.nested t)))
  have j : x ∈ closure (outsideRegion v) \ inside v :=
    ⟨k,fun t => i (subset_closure t)⟩
  rw [Traces.weight,twoJumps,piecewise_eq_of_notMem _ _ _ (mt (@frontier_subset_closure _ _ _ x) i),
    jump,jump,P.shell j,(P.exterior _ k).self_of_nhds,u.extension.shell j]
  simp only [Pi.sub_apply,Pi.add_apply,sub_sub]

theorem current (h : 0 < r) (x : Space) :
    fieldCurl (smoothField r (selfField v)) x =
      sheetCurrent r (areaMeasure (innerFace v)) (jump u.f P.P P.Q) x +
      sheetCurrent r (areaMeasure (outerFace v)) (jump u.g P.Q P.E) x := by
  have c : Continuous (fun y => density r (x-y)) :=
    (Mollifier.smooth r).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨C,k⟩ := c.bounded_above_of_compact_support
    ((Mollifier.compact h).comp_homeomorph (Homeomorph.subLeft x))
  have e : Integrable (fun y => density r (x-y) • u.weight y) (sheets v) :=
    u.integrable.bdd_smul C c.aestronglyMeasurable (Eventually.of_forall k)
  obtain ⟨i,j⟩ := integrable_add_measure.mp e
  rw [u.curl h,sheetCurrent,sheets,both,integral_add_measure i j]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [P.weight_inner] with y hy
    rw [hy]
  filter_upwards [P.weight_outer] with y hy
  rw [hy]

end Profiles

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
