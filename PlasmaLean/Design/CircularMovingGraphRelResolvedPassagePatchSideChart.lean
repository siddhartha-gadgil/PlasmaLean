/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideClasses

/-! # Two distinct traces determine the side near a chart center -/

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
variable {g : Flat} {U N T : Set Space} {b : Set ((ℝ × ℝ) × ℝ)}

private theorem classify {V : Set Space} {P : Space → Prop}
    (agree : ∀ x ∈ V, ∀ y ∈ V, x ∉ U → y ∉ U → (P x ↔ P y) → x ∈ T → y ∈ T)
    (h : ∃ x ∈ V, x ∉ U ∧ x ∈ T) (k : ∃ x ∈ V, x ∉ U ∧ x ∉ T)
    {x y : Space} (hx : x ∈ V) (hy : y ∈ V) (nx : x ∉ U) (ny : y ∉ U) :
    (P x ↔ P y) ↔ (x ∈ T ↔ y ∈ T) := by
  obtain ⟨a,i,j,p⟩ := h
  obtain ⟨b,s,m,q⟩ := k
  have side {z : Space} (g : z ∈ V) (n : z ∉ U) : (P z ↔ P a) ↔ z ∈ T := by
    have t := agree _ i _ s j m
    have u := agree _ i _ g j n
    have v := agree _ g _ s n m
    tauto
  rw [← side hx nx,← side hy ny]
  tauto

theorem pairs (chart : ∀ x ∈ g.source, x ∈ U ↔ (g x).2 = 0)
    (cb : Convex ℝ b) (sub : b ⊆ g.target)
    (st : ∀ z ∈ b, g.symm z ∈ N)
    (o : IsOpen T) (edge : ∀ x ∈ N, x ∈ frontier T → x ∈ U)
    (a : ∃ x ∈ g.source ∩ g ⁻¹' b, x ∉ U ∧ x ∈ T)
    (d : ∃ x ∈ g.source ∩ g ⁻¹' b, x ∉ U ∧ x ∉ T)
    {x y : Space} (hx : x ∈ g.source ∩ g ⁻¹' b) (hy : y ∈ g.source ∩ g ⁻¹' b)
    (nx : x ∉ U) (ny : y ∉ U) :
    (0 < (g x).2 ↔ 0 < (g y).2) ↔ (x ∈ T ↔ y ∈ T) :=
  classify (P:=fun w => 0 < (g w).2)
    (fun _ i _ j => class_of_side chart cb sub st o edge i j) a d hx hy nx ny

theorem chart_ball {x : Space} (hx : x ∈ g.source) (n : N ∈ 𝓝 x) :
    ∃ b, Convex ℝ b ∧ b ⊆ g.target ∧ (∀ z ∈ b, g.symm z ∈ N) ∧
      g.source ∩ g ⁻¹' b ∈ 𝓝 x := by
  have m : g.symm ⁻¹' N ∈ 𝓝 (g x) :=
    (g.symm.continuousAt (g.map_source hx)).preimage_mem_nhds (by rwa [g.left_inv hx])
  obtain ⟨r,p,d⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (g.open_target.mem_nhds (g.map_source hx)) m)
  exact ⟨_,convex_ball (g x) r,d.trans inter_subset_left,fun _ i => (d i).2,
    inter_mem (g.open_source.mem_nhds hx) ((g.continuousAt hx).preimage_mem_nhds
      (ball_mem_nhds _ p))⟩

end Patch

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
