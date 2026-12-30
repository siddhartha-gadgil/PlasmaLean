/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTracking

/-! # Physical field floor and calibrated orbit offsets at a marked surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}


open Mild.Pulse.Spatial Cuts

variable {τ β ε H : ℝ} {v : Device τ β}

/-- A lower bound on the field in tesla on the two reference marks. -/
def Floor (v : Device τ β) (ε H : ℝ) :=
  ∀ x ∈ firstMark v ∪ secondMark v, H ≤ ‖supportField v ε x‖

theorem positive_floor (v : Device τ β) (p : 0 < ε) :
    ∃ H > (0:ℝ), Floor v ε H := by
  obtain ⟨k,l,_,_,i,o⟩ := both_marks v p
  have c : IsCompact (firstMark v ∪ secondMark v) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.union
      v.pair.two.emb.periodicTorus.isCompact_range_torusMap
  have n : (firstMark v ∪ secondMark v).Nonempty :=
    (Set.range_nonempty _).mono subset_union_left
  have t : ContinuousOn (supportField v ε) (firstMark v ∪ secondMark v) :=
    (continuousOn_const.smul v.vac.contDiffOn.continuousOn).mono
      (union_subset v.pair.first v.pair.second)
  obtain ⟨x,h,m⟩ := c.exists_isMinOn n t.norm
  refine ⟨_,norm_pos_iff.mpr ?_,fun _ j => m j⟩
  rcases h with z|z
  · exact k.nonzero x (i.cover z).1
  exact l.nonzero x (o.cover z).1

theorem metric_mark {u : InteriorSeed v.poly}
    (p : 0 < ε) (e : u.RealizedTorus (v.v.field v.H) R Z)
    (s : range (Forms.torusMap R Z) ⊆ core v.v.R v.v.z)
    (q : 0 < H) (a : ∀ x ∈ range (Forms.torusMap R Z), H ≤ ‖supportField v ε x‖) :
    ∃ k : Collar (supportField v ε), Geometry k v ε (range (Forms.torusMap R Z)) ∧
      k.A = 1.001 / H ∧ Tracks k (range (Forms.torusMap R Z)) := by
  have t := field_rescale (S:=R) (w:=Z) (x:=u.ι) (B:=v.v.field v.H) (L:=1) (by simpa using e.field) one_pos
    (magnetic_positive p)
  have c : ContDiffOn ℝ 1 (supportField v ε) (core v.v.R v.v.z) :=
    contDiffOn_const.smul (v.vac.contDiffOn.of_le (by norm_num))
  have d : 0 < 1.001 / H := by positivity
  have b : ∀ x ∈ range (Forms.torusMap R Z), 1 < 1.001 / H * ‖supportField v ε x‖ := by
    intro x i
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (a x i) d.le)
    rw [div_mul_cancel₀ _ q.ne']
    norm_num
  obtain ⟨k,z,w,l⟩ := tracking_collar e.emb e.analytic e.irr t v.vac.isOpen c s d b
  exact ⟨k,z.geometry (fun _ _ => rfl),w,l⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
