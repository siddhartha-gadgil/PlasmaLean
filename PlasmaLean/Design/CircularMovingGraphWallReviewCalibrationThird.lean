/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationLaplacian

/-! # Third-order regularity of the vacuum solution up to the boundary -/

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

theorem Data.component (p : Data D U B) (h : Prepared D U B X) (e : Space) :
    ∃ w : Space → ℝ, ContDiff ℝ 3 w ∧ EqOn w (focus X e) U := by
  obtain ⟨Y,d,_,r⟩ := p.frame
  obtain ⟨T,c,t,j⟩ := p.smooth_jet r
  refine p.scalar (focus_reg h.c e) (focus_reg c e) ?_ ?_ (h.harmonic p.op e)
  · intro x hx
    rw [focus,focus,h.same (p.incl hx),t hx]
  intro x hx
  rw [focus_grad (h.c.of_le (by norm_num)),focus_grad (c.of_le (by norm_num)),
    h.jet (p.incl hx),j hx]

theorem Data.third (p : Data D U B) (h : Prepared D U B X) :
    ∃ Y : Space → Space, ContDiff ℝ 3 Y ∧ EqOn Y B U := by
  choose t c m using fun i : Fin 3 => p.component h (coordVec i)
  let Y : Space → Space := fun x => WithLp.toLp 2 (fun i => t i x)
  refine ⟨Y,(contDiff_piLp 2).mpr (fun i => c i),?_⟩
  intro x hx
  ext i
  change t i x = B x i
  rw [m i hx,focus,h.same hx]
  fin_cases i <;> simp [PiLp.inner_apply]

/-- The two extensions serve different purposes.  The closed one is C², while
a C³ representative proves the regularity of the field up to the boundary. -/
structure Complete (N : Set Space) (B : Space → Space) : Prop where
  closed : ∃ X, Extension N B X
  third : ∃ Y : Space → Space, ContDiff ℝ 3 Y ∧ EqOn Y B (closure N)

theorem Complete.regular (p : Complete N B) : ContDiffOn ℝ 3 B (closure N) := by
  obtain ⟨Y,c,e⟩ := p.third
  exact c.contDiffOn.congr e.symm

theorem Data.complete (p : Data D U B) (n : closure N ⊆ U) : Complete N B := by
  obtain ⟨X,h⟩ := p.closed
  obtain ⟨Y,c,t⟩ := p.third h
  exact ⟨⟨X,h.extension n⟩,Y,c,t.mono n⟩

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
