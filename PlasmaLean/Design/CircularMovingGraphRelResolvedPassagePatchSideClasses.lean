/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideData

/-! # A flattening chart divides any locally bounded region into two classes -/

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

abbrev Flat := OpenPartialHomeomorph Space ((ℝ × ℝ) × ℝ)
variable {g : Flat} {U N T : Set Space} {b : Set ((ℝ × ℝ) × ℝ)}

private theorem fill (chart : ∀ x ∈ g.source, x ∈ U ↔ (g x).2 = 0)
    (cb : Convex ℝ b) (sub : b ⊆ g.target)
    (st : ∀ z ∈ b, g.symm z ∈ N)
    (o : IsOpen T) (edge : ∀ x ∈ N, x ∈ frontier T → x ∈ U)
    {H : Set ((ℝ × ℝ) × ℝ)} (ch : Convex ℝ H) (nz : ∀ z ∈ H, z.2 ≠ 0)
    {x y : Space} (hx : x ∈ g.source ∩ g ⁻¹' b) (hy : y ∈ g.source ∩ g ⁻¹' b)
    (px : g x ∈ H) (py : g y ∈ H) (t : x ∈ T) : y ∈ T := by
  have pre := (cb.inter ch).isPreconnected.image g.symm
    (g.symm.continuousOn.mono (inter_subset_left.trans sub))
  have inc : closure T ∩ g.symm '' (b ∩ H) ⊆ T := by
    rintro _ ⟨cl, z, ⟨zb,zh⟩, rfl⟩
    by_contra no
    have hit := edge _ (st _ zb) (show g.symm z ∈ frontier T by
      rw [o.frontier_eq]; exact ⟨cl,no⟩)
    have l := (chart _ (g.map_target (sub zb))).mp hit
    rw [g.right_inv (sub zb)] at l
    exact nz z zh l
  exact pre.subset_of_closure_inter_subset o
    ⟨x,⟨g x,⟨hx.2,px⟩,g.left_inv hx.1⟩,t⟩ inc ⟨g y,⟨hy.2,py⟩,g.left_inv hy.1⟩

theorem class_of_side (chart : ∀ x ∈ g.source, x ∈ U ↔ (g x).2 = 0)
    (cb : Convex ℝ b) (sub : b ⊆ g.target)
    (st : ∀ z ∈ b, g.symm z ∈ N)
    (o : IsOpen T) (edge : ∀ x ∈ N, x ∈ frontier T → x ∈ U)
    {x y : Space} (hx : x ∈ g.source ∩ g ⁻¹' b) (hy : y ∈ g.source ∩ g ⁻¹' b)
    (nx : x ∉ U) (ny : y ∉ U)
    (same : 0 < (g x).2 ↔ 0 < (g y).2) (t : x ∈ T) : y ∈ T := by
  have lin : IsLinearMap ℝ (fun p : (ℝ × ℝ) × ℝ => p.2) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  by_cases i : 0 < (g x).2
  · exact fill chart cb sub st o edge (convex_halfSpace_gt lin 0) (fun _ h => ne_of_gt h)
      hx hy i (same.mp i) t
  exact fill chart cb sub st o edge (convex_halfSpace_lt lin 0) (fun _ h => ne_of_lt h)
    hx hy (lt_of_le_of_ne (le_of_not_gt i) (mt (chart _ hx.1).mpr nx))
    (lt_of_le_of_ne (le_of_not_gt (mt same.mpr i)) (mt (chart _ hy.1).mpr ny)) t

end Patch

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
