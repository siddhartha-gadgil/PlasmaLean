/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCorrected

/-! # Extension to a closed field through the pressure sheet -/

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

/-- Opposite-side assertions suffice near the pressure sheets. -/
theorem Data.other (p : Data D U B) {P : Space → Prop}
    (h : ∀ x ∈ frontier D, ∀ᶠ y in 𝓝 x, P y) (x : Space) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∉ D → P y := by
  by_cases t : x ∈ D
  · filter_upwards [p.op.mem_nhds t] with y hy using fun n => (n hy).elim
  exact (h x ⟨p.sub hx,fun h => t (interior_subset h)⟩).mono fun _ a _ => a

theorem Data.pasted (p : Data D U B) :
    ∃ (A : Space → Space) (f : Space → ℝ),
      ContDiff ℝ 1 A ∧ ContDiff ℝ 3 f ∧ EqOn A B U ∧
      EqOn (fderiv ℝ A) (fderiv ℝ B) U ∧
      ∀ x ∈ U, ∀ᶠ y in 𝓝 x,
        fieldCurl A y = 0 ∧ fieldDiv A y = f y ∧ (y ∈ D → f y = 0) := by
  obtain ⟨X,d,s,a⟩ := p.frame
  obtain ⟨P,g,c,k,m,r,o⟩ := p.exterior s a
  obtain ⟨T,j,e⟩ := p.normal
  have u : EqOn T P (frontier D) :=
    fun x hx => (e x (p.incl hx)).self_of_nhds.trans (m hx).symm
  have w : EqOn (fderiv ℝ T) (fderiv ℝ P) (frontier D) :=
    fun x hx => (e x (p.incl hx)).fderiv_eq.trans (r hx).symm
  obtain ⟨y,b⟩ := glue_one j c u w
  have l := blown (s.of_le (by norm_num)) k (fun x q => (a x q).z)
  refine ⟨_,_,y,l,?_,?_,?_⟩
  · intro x hx
    by_cases t : x ∈ D
    · rw [piecewise_eq_of_mem _ _ _ t]
      exact (e x hx).self_of_nhds
    rw [piecewise_eq_of_notMem _ _ _ t]
    exact m ⟨p.sub hx,fun h => t (interior_subset h)⟩
  · intro x hx
    rw [b]
    by_cases t : x ∈ D
    · rw [piecewise_eq_of_mem _ _ _ t]
      exact (e x hx).fderiv_eq
    rw [piecewise_eq_of_notMem _ _ _ t]
    exact r ⟨p.sub hx,fun h => t (interior_subset h)⟩
  intro x hx
  filter_upwards [p.other o x hx,p.vac x hx,(e x hx).eventually_nhds] with z hz hq he
  rw [fieldCurl,fieldDiv,b]
  by_cases t : z ∈ D
  · have v := (hq (subset_closure t)).congr (show T =ᶠ[𝓝 z] B from he)
    rw [piecewise_eq_of_mem _ _ _ t,indicator_of_notMem (notMem_compl_iff.mpr t)]
    exact ⟨v.curl,v.div,fun _ => rfl⟩
  rw [piecewise_eq_of_notMem _ _ _ t,indicator_of_mem (mem_compl t)]
  exact ⟨(hz t).1,(hz t).2,fun h => (t h).elim⟩

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
