/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapSecond

/-! # Nested bodies and parallel vessels in the reference labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

theorem open_body (i : CurvedFace) : IsOpen (body i) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

theorem inclusion (h : i.Outward (body i)) : range (chart i) ⊆ closure (body i) := by
  rw [i.closure_core_eq h]
  exact subset_union_right

theorem exterior (h : i.Outward (body i)) : range (chart i) ⊆ closure (closure (body i))ᶜ := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨r,b,t⟩ := h
  have ct : Continuous (fun s : ℝ => i.tube (s,z)) :=
    by
      change Continuous (fun s : ℝ => i.toTestFace.map z + s • -i.N z)
      fun_prop
  have c : Tendsto (fun s : ℝ => i.tube (s,z)) (𝓝[>] 0) (𝓝 (chart i z)) := by
    simpa [CurvedFace.tube,CurvedFace.ray,chart] using (ct.tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto c ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with s m n
  exact (t s ⟨m,n⟩ z).2

theorem nested (h : ReferenceStack i o l μ p q U V D) : Nested i o := by
  have x : range (chart i) ⊆ body o := (inclusion h.oi).trans h.nest
  have y : Disjoint (closure (body i)) (range (chart o)) :=
    o.core_off.mono_left h.nest
  refine ⟨h.dom.ci,h.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset),
    inclusion h.oi,?_,?_,y.mono_left (inclusion h.oi)⟩
  · exact (subset_inter x (exterior h.oi)).trans (open_body o).inter_closure
  · intro z hz
    have k : z ∈ (closure (body i))ᶜ := disjoint_left.mp y.symm hz
    have j := isClosed_closure.isOpen_compl.inter_closure
      (show z ∈ (closure (body i))ᶜ ∩ closure (body o) from ⟨k,inclusion h.oo hz⟩)
    rwa [inter_comm] at j

abbrev vessel (o : CurvedFace) (r : ℝ) := thickening r (closure (body o))
abbrev gap (o : CurvedFace) (r : ℝ) := vessel o r \ closure (body o)

theorem near_sheet (h : o.Outward (body o)) {r : ℝ} (p : 0 < r) :
    gap o r ⊆ thickening r (range (chart o)) := by
  intro x hx
  obtain ⟨vx,cx⟩ := hx
  rw [vessel,thickening_closure] at vx
  obtain ⟨y,hy,d⟩ := mem_thickening_iff.mp vx
  by_contra e
  have sub : ball x r ⊆ body o ∪ (closure (body o))ᶜ := by
    intro z hz
    by_cases c : z ∈ closure (body o)
    · rw [o.closure_core_eq h] at c
      refine Or.inl (c.resolve_right fun a => e ?_)
      exact mem_thickening_iff.mpr ⟨z,a,by rwa [dist_comm]⟩
    exact Or.inr c
  obtain ⟨z,_,a,b⟩ := isPreconnected_ball _ _ (open_body o) isClosed_closure.isOpen_compl
    sub ⟨y,by rwa [mem_ball,dist_comm],hy⟩ ⟨x,mem_ball_self p,cx⟩
  exact b (subset_closure a)

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
