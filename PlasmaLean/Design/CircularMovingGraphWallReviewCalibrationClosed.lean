/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationBond

/-! # A twice differentiable extension that stays curl-free on an open neighbourhood -/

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

structure Prepared (D U : Set Space) (B X : Space → Space) : Prop where
  c : ContDiff ℝ 2 X
  same : EqOn X B U
  jet : EqOn (fderiv ℝ X) (fderiv ℝ B) U
  law : ∀ x ∈ U, ∀ᶠ y in 𝓝 x,
    fieldCurl X y = 0 ∧ (y ∈ D → fieldDiv X y = 0)

theorem Data.closed (p : Data D U B) : ∃ X, Prepared D U B X := by
  obtain ⟨A,f,c,g,v,w,h⟩ := p.pasted
  have s (x : Space) (m : x ∈ U) : ContDiffAt ℝ 2 A x :=
    closed_two c.contDiffAt ((h x m).mono fun _ z => z.1)
      (g.contDiffAt.congr_of_eventuallyEq ((h x m).mono fun _ z => z.2.1))
  obtain ⟨X,cx,_,_,e⟩ := localized (n:=2) p.cp isOpen_univ (subset_univ _) s
  refine ⟨X,cx,fun x m => (e x m).self_of_nhds.trans (v m),
    fun x m => (e x m).fderiv_eq.trans (w m),?_⟩
  intro x m
  filter_upwards [h x m,(e x m).eventually_nhds] with y z ey
  rw [fieldCurl,fieldDiv,(show X =ᶠ[𝓝 y] A from ey).fderiv_eq]
  exact ⟨z.1,fun t => z.2.1.trans (z.2.2 t)⟩

theorem Prepared.extension (h : Prepared D U B X) (n : closure N ⊆ U) :
    Extension N B X := by
  refine ⟨h.c,h.same.mono n,h.jet.mono n,
    {x | ∀ᶠ y in 𝓝 x, fieldCurl X y = 0},isOpen_setOfPred_eventually_nhds,
    fun x q => (h.law x (n q)).mono fun _ z => z.1,
    (h.c.of_le (by norm_num)).contDiffOn,?_⟩
  exact fun x q => (show ∀ᶠ y in 𝓝 x, fieldCurl X y = 0 from q).self_of_nhds

theorem Data.extend (p : Data D U B) (n : closure N ⊆ U) :
    ∃ X, Extension N B X := by
  obtain ⟨X,c⟩ := p.closed
  exact ⟨X,c.extension n⟩

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
