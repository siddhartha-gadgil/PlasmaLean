/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptLinearize

/-! # The sign of the moved normal detects the two traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {Ψ : Space ≃ₜ Space} {f : CurvedFace} {S : Set Space}

theorem moved_sides (r : RegularMove Ψ) (o : f.Outward (core f.R f.z))
    (e : Ψ '' core f.R f.z = S) (s : IsOpen S)
    {q : Plane} (b : movedPoint Ψ f q ∈ frontier S)
    {v : Space} (j : 0 < ⟪movedNormal Ψ f q,v⟫) :
    (∀ᶠ z in cone v, movedPoint Ψ f q + z.1 • z.2 ∈ S) ∧
    (∀ᶠ z in cone (-v), movedPoint Ψ f q + z.1 • z.2 ∉ closure S) := by
  obtain ⟨g,d,h⟩ := PlanarCap.moved f o r q
  rw [e] at h
  rw [s.frontier_eq] at b
  have a := h.self_of_nhds
  have z : g (movedPoint Ψ f q) = 0 :=
    le_antisymm (le_of_not_gt fun w => (a.2.mpr w) b.1)
      (le_of_not_gt fun w => b.2 (a.1.mpr w))
  rw [movedNormal,real_inner_smul_left] at j
  have p := pos_of_mul_pos_right j (inv_nonneg.mpr (norm_nonneg _))
  have left := linearization d.hasFDerivAt z v
  have right := linearization d.hasFDerivAt z (-v)
  rw [innerSL_apply_apply,inner_neg_left] at left
  rw [innerSL_apply_apply,inner_neg_left,inner_neg_right,neg_neg] at right
  have u (w : Space) : Tendsto (fun z : ℝ × Space => z.1) (cone w) (𝓝[>] 0) := tendsto_fst
  constructor
  · filter_upwards [(u v).eventually self_mem_nhdsWithin,
      (approach _ v).eventually h,left.eventually (gt_mem_nhds (neg_neg_of_pos p))]
      with y ht hy gy
    apply hy.1.mpr
    simpa only [zero_mul] using (div_lt_iff₀ (show 0 < y.1 from ht)).mp gy
  filter_upwards [(u (-v)).eventually self_mem_nhdsWithin,
    (approach _ (-v)).eventually h,right.eventually (lt_mem_nhds p)]
    with y ht hy gy
  apply hy.2.mpr
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < y.1 from ht)).mp gy

def boundary (r : RegularMove Ψ) (f : CurvedFace) {X Y : Space → Space}
    (a : Continuous X) (b : Continuous Y) : Face where
  F := movedPoint Ψ f
  n := movedNormal Ψ f
  J := fun q => X (movedPoint Ψ f q) - Y (movedPoint Ψ f q)
  c := (r.point_smooth f).of_le (by norm_num)
  cn := (r.normal_smooth f).continuous
  cj := (a.comp (r.point_smooth f).continuous).sub (b.comp (r.point_smooth f).continuous)
  unit := r.normal_unit f

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
