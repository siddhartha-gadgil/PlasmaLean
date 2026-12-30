/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchData

/-! # Selecting a neighbourhood of a regular zero -/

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

variable {B : Space → Space} {k : Collar B} {U : Set Space}

/-- Localize at a known regular point of the sheet. -/
theorem at_origin (d : IsCompact (closure k.Ω)) (s : k.sheet ⊆ U)
    {x : Space} (a : x ∈ k.sheet) (n : gradient k.h x ≠ 0) :
    Nonempty (Patch k U) := by
  obtain ⟨m⟩ := mask_exists k d
  let V := interior (k.strip (k.δ/2))
  have i : x ∈ V := by
    rw [show V = interior _ from rfl,mem_interior_iff_mem_nhds]
    have c := k.continuous.continuousAt
      (mem_of_superset (k.domain.mem_nhds a.1) subset_closure)
    have t : |k.h x| < k.δ/2 := by rw [a.2,abs_zero]; exact half_pos k.positive
    filter_upwards [k.domain.mem_nhds a.1,c.abs.preimage_mem_nhds (gt_mem_nhds t)]
      with y hy h
    exact ⟨subset_closure hy,(show |k.h y| < k.δ/2 from h).le⟩
  obtain ⟨r,p,b⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds i)
  obtain ⟨η,h,g,u,f⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
      (isOpen_ball (x:=x) (ε:=r)) isClosed_closedBall
      (closedBall_subset_ball (half_lt_self p))
  have t : tsupport η ⊆ closedBall x r := by
    rw [tsupport,u]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have c : IsCompact (tsupport η) :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport η) t
  have j := m.inside k.h (interior_subset i)
  refine ⟨⟨m,η,by simpa using h,fun z => g (mem_range_self z),c,
    (t.trans b).trans interior_subset,x,?_,j.eq_of_nhds.trans a.2,?_,?_⟩⟩
  · filter_upwards [closedBall_mem_nhds x (half_pos p)] with z hz
    exact (f z).mp hz
  · unfold Rapid.normal gradient
    rw [j.fderiv_eq]
    exact n
  · obtain ⟨r',p',t'⟩ := c.exists_cthickening_subset_open isOpen_interior (t.trans b)
    refine ⟨r',p',?_⟩
    intro z hz l
    have u' := interior_subset (t' hz)
    exact s ⟨k.strip_subset (half_lt_self k.positive) u',
      (m.inside k.h u').eq_of_nhds.symm.trans l⟩

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
