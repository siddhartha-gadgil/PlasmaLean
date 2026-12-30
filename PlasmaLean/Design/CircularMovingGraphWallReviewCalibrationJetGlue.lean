/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationTraceJet

/-! # Gluing continuous first and second derivatives by zero traces -/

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

theorem indicator_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Space → E} (c : ContDiff ℝ 1 b)
    (z : ∀ x ∈ frontier U, b x = 0 ∧ fderiv ℝ b x = 0) :
    ContDiff ℝ 1 (U.indicator b) ∧ fderiv ℝ (U.indicator b) = U.indicator (fderiv ℝ b) := by
  obtain ⟨d,e⟩ := contDiff_one_iff_fderiv.mp c
  have a (x : Space) : HasFDerivAt (U.indicator b) (U.indicator (fderiv ℝ b) x) x := by
    by_cases h : x ∈ interior U
    · rw [indicator_of_mem (interior_subset h)]
      apply (d x).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy using indicator_of_mem hy _
    by_cases k : x ∈ closure U
    · obtain ⟨p,q⟩ := z x ⟨k,h⟩
      have r : U.indicator b x = 0 := by simp [indicator,p]
      have s : U.indicator (fderiv ℝ b) x = 0 := by simp [indicator,q]
      have t := hasFDerivAt_iff_isLittleO.mp (d x).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO]
      simp only [p,q,r,s,zero_apply,sub_zero] at t ⊢
      apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      filter_upwards [t.bound hε] with y hy
      exact le_trans (norm_indicator_le_norm_self _ _) hy
    · rw [indicator_of_notMem (mt (fun h => subset_closure h) k)]
      apply (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds k] with y hy
      exact indicator_of_notMem (mt (fun h => subset_closure h) hy) _
  refine ⟨?_,funext fun x => (a x).fderiv⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (a x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (U.indicator b) = U.indicator (fderiv ℝ b) from funext fun x => (a x).fderiv]
  exact e.indicator fun x hx => (z x hx).2

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
