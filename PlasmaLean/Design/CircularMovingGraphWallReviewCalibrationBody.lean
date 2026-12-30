/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationSides

/-! # Continuous heights and the open region below a graph -/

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

structure Small (b : Audit.Custom.Normal Ψ i) (g : Label) : Prop where
  cont : Continuous g
  desc : i.Descends g
  bound : ∀ q, |g q| < b.width

def graph (Ψ : Space ≃ₜ Space) (i : CurvedFace) (g : Label) :=
  range (fun p => line Ψ i (g p,p))

/-- The old bounded solid off the closed collar, and r < g inside. -/
def body (P : Set Space) (b : Audit.Custom.Normal Ψ i) (g : Label) : Set Space :=
  {x | if x ∈ b.band then distOut b x < along b g x else x ∈ P}

def above (P : Set Space) (b : Audit.Custom.Normal Ψ i) (g : Label) : Set Space :=
  {x | if x ∈ b.band then along b g x < distOut b x else x ∉ P}

theorem off_body (e : x ∉ b.band) : x ∈ body P b g ↔ x ∈ P := by simp [body,e]

theorem off_above (e : x ∉ b.band) : x ∈ above P b g ↔ x ∉ P := by simp [above,e]

theorem on_body (c : Small b g) (h : |r| ≤ b.width) (p : Plane) :
    line Ψ i (r,p) ∈ body P b g ↔ r < g p := by
  simp only [body,mem_ofPred,line_mem b h p,ite_true,(coord_unique b h p).1,along_line b h p c.desc]

theorem on_above (c : Small b g) (h : |r| ≤ b.width) (p : Plane) :
    line Ψ i (r,p) ∈ above P b g ↔ g p < r := by
  simp only [above,mem_ofPred,line_mem b h p,ite_true,(coord_unique b h p).1,along_line b h p c.desc]

theorem graph_mem (c : Small b g) : graph Ψ i g ⊆ b.band := by
  rintro _ ⟨p,rfl⟩
  exact line_mem b (c.bound p).le p

theorem graph_on (c : Small b g) (h : |r| ≤ b.width) (p : Plane) :
    line Ψ i (r,p) ∈ graph Ψ i g ↔ r = g p := by
  refine ⟨?_,fun e => ⟨p,by rw [e]⟩⟩
  rintro ⟨q,e⟩
  obtain ⟨d,k⟩ := unique b (c.bound q).le h e
  exact d.symm.trans (c.desc _ _ k)

theorem graph_off (c : Small b g) (x : Space) :
    x ∉ graph Ψ i g ↔ x ∈ body P b g ∨ x ∈ above P b g := by
  by_cases e : x ∈ b.band
  · obtain ⟨r,h,p,rfl⟩ := form e
    rw [graph_on c h,on_body c h,on_above c h]
    exact ne_iff_lt_or_gt
  rw [off_body e,off_above e]
  exact iff_of_true (fun h => e (graph_mem c h)) (em _)

theorem separate (c : Small b g) : Disjoint (body P b g) (above P b g) := by
  apply disjoint_left.mpr
  intro x a d
  by_cases e : x ∈ b.band
  · obtain ⟨r,h,p,rfl⟩ := form e
    exact ((on_body c h p).mp a).not_gt ((on_above c h p).mp d)
  exact (off_above e).mp d ((off_body e).mp a)

theorem cell (x : Space) (h : x ∈ b.band) :
    ∃ z ∈ cellBand b.width, line Ψ i z = x := by
  obtain ⟨⟨r,p⟩,⟨t,u⟩,rfl⟩ := h
  exact ⟨(-r,p),⟨abs_le.mp ((abs_neg r).le.trans (abs_le.mpr t)),u⟩,
    by rw [line_tube,neg_neg]⟩

theorem part_closed (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i)
    (K : Set Space) {E : Set BoxPoint} (k : IsClosed E)
    (a : ∀ z ∈ cellBand b.width, line Ψ i z ∈ K ↔ z ∈ E) : IsClosed (b.band ∩ K) := by
  have e : b.band ∩ K = line Ψ i '' (cellBand b.width ∩ E) := by
    ext x
    constructor
    · rintro ⟨y,z⟩
      obtain ⟨w,v,rfl⟩ := cell _ y
      exact ⟨w,⟨v,(a w v).mp z⟩,rfl⟩
    rintro ⟨w,⟨u,v⟩,rfl⟩
    exact ⟨line_mem b (abs_le.mpr u.1) w.2,(a w u).mpr v⟩
  rw [e]
  exact (((compact_cellBand _).inter_right k).image (line_smooth h i).continuous).isClosed

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
