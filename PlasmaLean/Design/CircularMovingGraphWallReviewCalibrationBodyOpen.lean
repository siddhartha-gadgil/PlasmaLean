/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationBody

/-! # The graph contains the entire frontier of the open displaced solid -/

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

private theorem open_by_band {S U : Set Space} (c : IsClosed (b.band ∩ Sᶜ)) (o : IsOpen U)
    (sub : S ⊆ U ∪ strip b) (e : ∀ x ∉ b.band, x ∈ U → x ∈ S) : IsOpen S := by
  have eq : S = (U ∪ strip b) \ (b.band ∩ Sᶜ) := by
    ext x
    refine ⟨fun z => ⟨sub z,fun t => t.2 z⟩,?_⟩
    rintro ⟨h,z⟩
    by_cases y : x ∈ b.band
    · exact by_contra (fun r => z ⟨y,r⟩)
    exact e _ y (h.resolve_right fun w => y (subset_band b w))
  rw [eq]
  exact (o.union (strip_open b)).sdiff c

theorem body_open (a : Solid Ψ i P) (c : Small b g) : IsOpen (body P b g) := by
  refine open_by_band (b := b) ?_ a.op ?_ (fun _ y => (off_body y).mpr)
  · refine part_closed a.reg b _ (isClosed_le (c.cont.comp continuous_snd)
      (continuous_fst : Continuous (Prod.fst : BoxPoint → ℝ))) ?_
    rintro ⟨r,p⟩ ⟨t,_⟩
    rw [mem_compl_iff,on_body c (abs_le.mpr t)]
    exact not_lt
  intro x hx
  by_cases u : x ∈ b.band
  · obtain ⟨r,t,p,rfl⟩ := form u
    rcases lt_or_ge r 0 with e|e
    · exact Or.inl ((mem_solid a b t p).mpr e)
    exact Or.inr ⟨r,by rw [abs_of_nonneg e]; exact
      ((on_body c t p).mp hx).trans (abs_lt.mp (c.bound p)).2,p,rfl⟩
  exact Or.inl ((off_body u).mp hx)

theorem above_open (a : Solid Ψ i P) (c : Small b g) : IsOpen (above P b g) := by
  refine open_by_band (b := b) (U := (closure P)ᶜ) ?_ isClosed_closure.isOpen_compl ?_
    (fun _ y e => (off_above y).mpr (fun d => e (subset_closure d)))
  · refine part_closed a.reg b _ (isClosed_le (continuous_fst :
      Continuous (Prod.fst : BoxPoint → ℝ)) (c.cont.comp continuous_snd)) ?_
    rintro ⟨r,p⟩ ⟨t,_⟩
    rw [mem_compl_iff,on_above c (abs_le.mpr t)]
    exact not_lt
  intro x hx
  by_cases u : x ∈ b.band
  · obtain ⟨r,t,p,rfl⟩ := form u
    rcases lt_or_ge 0 r with e|e
    · exact Or.inl (positive a b ⟨(r,p),⟨⟨e,(abs_le.mp t).2⟩,trivial⟩,rfl⟩)
    right
    exact ⟨r,abs_lt.mpr ⟨(abs_lt.mp (c.bound p)).1.trans ((on_above c t p).mp hx),
      e.trans_lt b.pos⟩,p,rfl⟩
  left
  rw [mem_compl_iff,a.cl]
  intro v
  obtain ⟨p,rfl⟩ := v.resolve_left ((off_above u).mp hx)
  exact u (sheet_mem b p)

theorem frontier_subset (a : Solid Ψ i P) (c : Small b g) :
    frontier (body P b g) ⊆ graph Ψ i g := by
  have e : closure (body P b g) ⊆ (above P b g)ᶜ :=
    closure_minimal (fun _ m => fun n => disjoint_left.mp (separate c) m n) (above_open a c).isClosed_compl
  rw [frontier,(body_open a c).interior_eq]
  rintro x ⟨y,z⟩
  by_contra n
  exact e y (((graph_off c x).mp n).resolve_left z)

theorem body_compact (a : Solid Ψ i P) (cp : IsCompact (closure P))
    (b : Audit.Custom.Normal Ψ i) (g : Label) : IsCompact (closure (body P b g)) := by
  have d := cp.union (compact b a.reg)
  refine d.of_isClosed_subset isClosed_closure (closure_minimal ?_ d.isClosed)
  intro x hx
  by_cases e : x ∈ b.band
  · exact Or.inr e
  exact Or.inl (subset_closure ((off_body e).mp hx))

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
