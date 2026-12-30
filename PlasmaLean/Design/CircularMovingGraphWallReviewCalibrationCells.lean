/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationThird

/-! # Boundary and vacuum data for the three actual reference cells -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

private theorem boundary_values {D Ω : Set Space} (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0) :
    (∀ x ∈ closure D, fieldCurl B x = 0) ∧ ∀ x ∈ closure D, fieldDiv B x = 0 := by
  have d := (cb.continuousOn_fderiv_of_isOpen op le_rfl).mono sub
  have z : EqOn (fieldCurl B) 0 D := fun x hx => curl x hx
  have w : EqOn (fieldDiv B) 0 D := fun x hx => div x hx
  have c : ContinuousOn (fieldCurl B) (closure D) := by
    rw [show fieldCurl B = curlCLM ∘ fderiv ℝ B from funext fun x => by
      rw [fieldCurl,Forms.curlOp_eq_curl]; rfl]
    exact curlCLM.continuous.comp_continuousOn d
  have e : ContinuousOn (fieldDiv B) (closure D) := by
    rw [trace_eq]
    exact divergenceCLM.continuous.comp_continuousOn d
  exact ⟨z.of_subset_closure c continuousOn_const subset_closure Subset.rfl,
    w.of_subset_closure e continuousOn_const subset_closure Subset.rfl⟩

theorem side (s : Side N B) (o : IsOpen D)
    (e : closure D = closure N) (r : Reach (frontier D) B) :
    Complete N B := by
  obtain ⟨Ω,t,m,c⟩ := s.ext
  obtain ⟨f,g⟩ := boundary_values t m c s.curl s.div
  have p : Data D (closure N) B := by
    refine ⟨o,s.cp,fun x h => e.subset h.1,e.symm.subset,r,?_⟩
    intro x _
    exact Eventually.of_forall fun y hy =>
      ⟨c.contDiffAt (t.mem_nhds (m (e.subset hy))),f _ (e.subset hy),g _ (e.subset hy)⟩
  exact p.complete Subset.rfl

theorem boundary (t : Solid Ψ i U) : frontier U = range (movedPoint Ψ i) := by
  rw [frontier,t.op.interior_eq,t.cl]
  ext x
  constructor
  · exact fun g => g.1.resolve_left g.2
  rintro ⟨p,rfl⟩
  exact ⟨Or.inr (mem_range_self _),t.not_mem p⟩

theorem rings {o : CurvedFace} (a : Solid Ψ i U) (t : Solid Ψ o D)
    (m : closure U ⊆ D) (e : closure (D \ closure U) = closure D \ U) :
    frontier (D \ closure U) = range (movedPoint Ψ i) ∪ range (movedPoint Ψ o) := by
  rw [← boundary a,← boundary t,frontier,(t.op.sdiff isClosed_closure).interior_eq,e,
    frontier,frontier,t.op.interior_eq,a.op.interior_eq]
  ext x
  constructor
  · rintro ⟨⟨c,g⟩,f⟩
    by_cases k : x ∈ D
    · exact Or.inl ⟨Classical.byContradiction fun z => f ⟨k,z⟩,g⟩
    exact Or.inr ⟨c,k⟩
  rintro (⟨h,g⟩|⟨h,g⟩)
  · exact ⟨⟨subset_closure (m h),g⟩,fun z => z.2 h⟩
  exact ⟨⟨h,fun z => g (m (subset_closure z))⟩,fun z => g z.1⟩

theorem exterior_boundary (t : Solid Ψ i U) (e : closure (interior Uᶜ) = Uᶜ) :
    frontier (interior Uᶜ) = range (movedPoint Ψ i) := by
  rw [← boundary t,← frontier_compl U,frontier,frontier,e,interior_interior,
    t.op.isClosed_compl.closure_eq]

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
