/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationSigns

/-! # Each entire corrected collar has the prescribed inside and outside -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem region_mem (a : Solid Ψ i P) (b : Audit.Custom.Normal Ψ i)
    (q : Plane) (h : |r| ≤ b.width) (n : r ≠ 0) :
    line Ψ i (r,q) ∈ P ∪ (closure P)ᶜ := by
  by_cases y : line Ψ i (r,q) ∈ P
  · exact Or.inl y
  right
  intro e
  rw [a.cl] at e
  obtain ⟨p,z⟩ := e.resolve_left y
  rw [← zero Ψ i p] at z
  exact n (unique b h ((abs_zero (α:=ℝ)).le.trans b.pos.le) z.symm).1

theorem negative (a : Solid Ψ i P) (b : Audit.Custom.Normal Ψ i) :
    line Ψ i '' (Ico (-b.width) 0 ×ˢ (univ : Set Plane)) ⊆ P := by
  have c : IsPreconnected (line Ψ i '' (Ico (-b.width) 0 ×ˢ (univ : Set Plane))) :=
    (isPreconnected_Ico.prod isPreconnected_univ).image (line Ψ i)
      (line_smooth a.reg i).continuous.continuousOn
  refine c.subset_left_of_subset_union a.op isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ ?_
  · rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
    change r ∈ Ico _ _ at hr
    exact region_mem a b p (abs_le.mpr ⟨hr.1,hr.2.le.trans b.pos.le⟩) hr.2.ne
  obtain ⟨d,pd,part⟩ := a.oriented
  obtain ⟨r,⟨⟨s,h,p,e⟩,sign⟩,t⟩ := (((sign_near a.reg b 0).filter_mono
    (nhdsLT_le_nhdsNE _)).and (Ioo_mem_nhdsLT (neg_lt_zero.mpr pd))).exists
  rw [← e,(coord_unique b h.le p).1] at sign
  have n : s < 0 := ((mul_pos_iff.mp sign).resolve_left
    (fun z => (inv_lt_zero.mpr t.2).not_ge z.1.le)).2
  refine ⟨_,⟨(s,p),⟨⟨(abs_lt.mp h).1.le,n⟩,trivial⟩,e⟩,?_⟩
  rw [← a.image]
  apply mem_image_of_mem
  simpa only [neg_neg] using (part (-r) ⟨neg_pos.mpr t.2,neg_lt.mp t.1⟩ 0).1

theorem positive (a : Solid Ψ i P) (b : Audit.Custom.Normal Ψ i) :
    line Ψ i '' (Ioc 0 b.width ×ˢ (univ : Set Plane)) ⊆ (closure P)ᶜ := by
  have c : IsPreconnected (line Ψ i '' (Ioc 0 b.width ×ˢ (univ : Set Plane))) :=
    (isPreconnected_Ioc.prod isPreconnected_univ).image (line Ψ i)
      (line_smooth a.reg i).continuous.continuousOn
  refine c.subset_left_of_subset_union isClosed_closure.isOpen_compl a.op
    (disjoint_compl_left.mono_right subset_closure) ?_ ?_
  · rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
    change r ∈ Ioc _ _ at hr
    exact Or.symm (region_mem a b p ((abs_of_pos hr.1).le.trans hr.2) hr.1.ne')
  obtain ⟨d,pd,part⟩ := a.oriented
  obtain ⟨r,⟨⟨s,h,p,e⟩,sign⟩,t⟩ := (((sign_near a.reg b 0).filter_mono
    (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT pd)).exists
  rw [← e,(coord_unique b h.le p).1] at sign
  have n := (mul_pos_iff_of_pos_left (inv_pos.mpr t.1)).mp sign
  refine ⟨_,⟨(s,p),⟨⟨n,(abs_lt.mp h).2.le⟩,trivial⟩,e⟩,?_⟩
  rw [← a.image,← Ψ.image_closure,mem_compl_iff,Ψ.injective.mem_set_image]
  exact (part r t 0).2

theorem mem_solid (a : Solid Ψ i P) (b : Audit.Custom.Normal Ψ i)
    (hr : |r| ≤ b.width) (p : Plane) : line Ψ i (r,p) ∈ P ↔ r < 0 := by
  rcases lt_trichotomy r 0 with d|rfl|d
  · exact iff_of_true (negative a b ⟨(r,p),⟨⟨(abs_le.mp hr).1,d⟩,trivial⟩,rfl⟩) d
  · rw [zero]
    exact iff_of_false (a.not_mem p) (lt_irrefl _)
  · exact iff_of_false (fun h => positive a b
      ⟨(r,p),⟨⟨d,(abs_le.mp hr).2⟩,trivial⟩,rfl⟩ (subset_closure h)) d.not_gt

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
