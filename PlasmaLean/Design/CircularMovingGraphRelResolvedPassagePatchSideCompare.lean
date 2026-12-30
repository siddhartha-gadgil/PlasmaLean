/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideChart
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSliceChords

/-! # Local equivalence between positive height and a chosen geometric side -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

variable {B : Space → Space}

namespace Patch
variable {g : Flat} {U N T : Set Space} {x : Space} {f : Space → ℝ}

/-- Compare an arbitrary regular defining function with region membership.
Both chart half-balls are connected. Each test therefore agrees with a
choice of orientation on the whole neighborhood. -/
theorem compare (chart : ∀ x ∈ g.source, x ∈ U ↔ (g x).2 = 0)
    (hx : x ∈ g.source) (o : IsOpen T) (bd : frontier T = U)
    (cl : x ∈ closure T) (ext : x ∈ closure (closure T)ᶜ)
    (a : Continuous f) (z : f x = 0) (n : gradient f x ≠ 0)
    (trace : ∀ y ∈ U, f y = 0) (e : ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ U) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ w ∈ V, y ∉ U → w ∉ U →
      ((0 < f y ↔ 0 < f w) ↔ (y ∈ T ↔ w ∈ T)) := by
  obtain ⟨b,c,s,m,i⟩ := chart_ball hx (show {y | f y = 0 → y ∈ U} ∈ 𝓝 x from e)
  obtain ⟨p,u,d⟩ := mem_closure_iff_nhds.mp cl _ i
  obtain ⟨q,v,j⟩ := mem_closure_iff_nhds.mp ext _ i
  obtain ⟨r,l,h⟩ := Metric.mem_nhds_iff.mp i
  obtain ⟨⟨p',u',d'⟩,⟨q',v',j'⟩⟩ := both_sides z n l
  refine ⟨_,i,?_⟩
  intro y yb w wb yn wn
  have A : ∀ y, (f y = 0 → y ∈ U) → y ∈ frontier {z | 0 < f z} → y ∈ U :=
    fun y l u => l (show 0 = f y from (frontier_lt_subset_eq continuous_const a) u).symm
  have B := pairs (T:={z | 0 < f z}) chart c s m (isOpen_lt continuous_const a) A
    ⟨q',h v',fun m => j'.ne (trace _ m).symm,j'⟩
    ⟨p',h u',fun m => d'.ne (trace _ m),not_lt_of_ge d'.le⟩ yb wb yn wn
  refine B.symm.trans (pairs chart c s m o (fun _ _ l => bd.subset l)
    ⟨p,u,?_,d⟩ ⟨q,v,?_,fun l => j (subset_closure l)⟩ yb wb yn wn)
  · rw [← bd,o.frontier_eq]
    exact fun h => h.2 d
  rw [← bd]
  exact fun h => j h.1

end Patch

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
