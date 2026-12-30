/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationHessian

/-! # Local data for extension up to compact pieces of a vacuum region -/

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

/-- The open region may be larger than the vessel, as on its external side. -/
structure Data (D U : Set Space) (B : Space → Space) : Prop where
  op : IsOpen D
  cp : IsCompact U
  incl : frontier D ⊆ U
  sub : U ⊆ closure D
  reach : Reach (frontier D) B
  vac : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ closure D → VacuumJet B y

theorem Data.vacuum (p : Data D U B) {x : Space} (q : x ∈ U) : VacuumJet B x :=
  (p.vac x q).self_of_nhds (p.sub q)

theorem Data.edge (p : Data D U B) : IsCompact (frontier D) :=
  p.cp.of_isClosed_subset isClosed_frontier p.incl

theorem Data.frame (p : Data D U B) :
    ∃ (X : Space → Space) (d : Space → ℝ), ContDiff ℝ 14 d ∧
      ∀ x ∈ frontier D, Retraction (frontier D) B X d x := by
  obtain ⟨X,d,a⟩ := p.reach
  obtain ⟨e,ce,_,_,eq⟩ := localized (n:=14) p.edge isOpen_univ (subset_univ _)
    (f:=d) (fun x h => (a x h).s)
  exact ⟨X,e,ce,fun x h => (a x h).patch Subset.rfl EventuallyEq.rfl (eq _ h)⟩

theorem Data.normal (p : Data D U B) :
    ∃ T : Space → Space, ContDiff ℝ 1 T ∧ ∀ x ∈ U, T =ᶠ[𝓝 x] B := by
  obtain ⟨T,e,_,_,f⟩ := localized (n:=1) p.cp isOpen_univ (subset_univ _)
    (f:=B) (fun _ h => (p.vacuum h).c)
  exact ⟨T,e,f⟩

theorem VacuumJet.congr {T : Space → Space} (p : VacuumJet B x)
    (e : T =ᶠ[𝓝 x] B) : VacuumJet T x := by
  refine ⟨p.c.congr_of_eventuallyEq e,?_,?_⟩
  · rw [fieldCurl,e.fderiv_eq]
    exact p.curl
  rw [fieldDiv,e.fderiv_eq]
  exact p.div

theorem Data.smooth_jet (p : Data D U B)
    (a : ∀ x ∈ frontier D, Retraction (frontier D) B X d x) :
    ∃ T : Space → Space, ContDiff ℝ 13 T ∧ EqOn T B (frontier D) ∧
      EqOn (fderiv ℝ T) (fderiv ℝ B) (frontier D) := by
  have t (x : Space) (h : x ∈ frontier D) :=
    (a x h).jet (p.vacuum (p.incl h)) (fun y hy => (a y hy).on)
  obtain ⟨T,ct,_,_,e⟩ := localized (n:=13) p.edge isOpen_univ (subset_univ _)
    (f:=jetTrace B X d) (fun x h => (t x h).1)
  exact ⟨T,ct,fun x h => (e x h).self_of_nhds.trans (t x h).2.1,
    fun x h => (e x h).fderiv_eq.trans (t x h).2.2⟩

theorem Data.closed_trace (p : Data D U B)
    (a : ∀ x ∈ frontier D, Retraction (frontier D) B X d x) :
    ∃ T : Space → Space, ContDiff ℝ 13 T ∧ EqOn T B (frontier D) ∧
      ∀ x ∈ frontier D, ∀ᶠ y in 𝓝 x, fieldCurl T y = 0 := by
  obtain ⟨T,ct,_,_,e⟩ := localized (n:=13) p.edge isOpen_univ (subset_univ _)
    (f:=pullTrace B X) (fun x h => (a x h).pull.2)
  refine ⟨T,ct,fun x h => (e x h).self_of_nhds.trans (a x h).pull.1,?_⟩
  intro x h
  have g := (a x h).closed (fun _ hy =>
    ⟨(p.vacuum (p.incl hy)).c,(p.vacuum (p.incl hy)).curl⟩)
  filter_upwards [g,(e x h).eventually_nhds] with y hy ey
  rw [fieldCurl,(show T =ᶠ[𝓝 y] pullTrace B X from ey).fderiv_eq]
  exact hy

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
