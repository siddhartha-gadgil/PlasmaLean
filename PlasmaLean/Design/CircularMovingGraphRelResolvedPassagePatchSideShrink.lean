/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideCompare

/-! # A compact test with the same regular point and a buffered side law -/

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
variable {U T V : Set Space} {k : Collar B}

theorem around (P : Patch k U) : tsupport P.η ∈ 𝓝 P.origin := by
  filter_upwards [P.one] with x e
  exact subset_tsupport P.η (show P.η x ≠ 0 from e.symm ▸ one_ne_zero)

theorem shrink (P : Patch k U) (eq : frontier T = U) (m : V ∈ 𝓝 P.origin)
    (d : ∀ x ∈ V, ∀ y ∈ V, x ∉ U → y ∉ U →
      ((0 < P.m.localize k.h x ↔ 0 < P.m.localize k.h y) ↔ (x ∈ T ↔ y ∈ T))) :
    ∃ R : Patch k U, PairedSide R T := by
  obtain ⟨δ,_,n⟩ := P.near
  have i := mem_interior_iff_mem_nhds.mpr (inter_mem P.around m)
  obtain ⟨r,p,b⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds i)
  obtain ⟨η,h,g,u,f⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
      (isOpen_ball (x:=P.origin) (ε:=r)) isClosed_closedBall
      (closedBall_subset_ball (half_lt_self p))
  have t : tsupport η ⊆ closedBall P.origin r := by
    rw [tsupport,u]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have c : IsCompact (tsupport η) :=
    (isCompact_closedBall P.origin r).of_isClosed_subset (isClosed_tsupport η) t
  obtain ⟨r',p',t'⟩ := c.exists_cthickening_subset_open isOpen_interior (t.trans b)
  have l := t'.trans interior_subset
  refine ⟨⟨P.m,η,by simpa using h,fun z => g (mem_range_self z),c,
    ((t.trans b).trans interior_subset).trans (inter_subset_left.trans P.support),
    P.origin,?_,P.zero,P.regular,⟨r',p',?_⟩⟩,r',p',?_⟩
  · filter_upwards [closedBall_mem_nhds P.origin (half_pos p)] with z hz
    exact (f z).mp hz
  · exact fun z hz => n z (self_subset_cthickening _ (l hz).1)
  intro x hx y hy
  rw [eq]
  exact d x (l hx).2 y (l hy).2

end Patch

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
