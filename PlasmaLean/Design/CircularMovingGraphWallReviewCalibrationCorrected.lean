/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationInput

/-! # Closed trace with fourth-order vanishing of the divergence on the sheet -/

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

theorem Data.exterior (p : Data D U B) (s : ContDiff ℝ 14 d)
    (a : ∀ x ∈ frontier D, Retraction (frontier D) B X d x) :
    ∃ (P : Space → Space) (g : Space → ℝ),
      ContDiff ℝ 1 P ∧ ContDiff ℝ 3 g ∧ EqOn P B (frontier D) ∧
      EqOn (fderiv ℝ P) (fderiv ℝ B) (frontier D) ∧
      ∀ x ∈ frontier D, ∀ᶠ y in 𝓝 x,
        fieldCurl P y = 0 ∧ fieldDiv P y = d y ^ 4 * g y := by
  obtain ⟨T,t,e,c⟩ := p.closed_trace a
  have q : ContDiff ℝ 11 (fieldDiv T) := by
    rw [trace_eq]
    exact divergenceCLM.contDiff.comp (t.fderiv_right (by norm_num))
  obtain ⟨v,g,cv,cg,z,r⟩ := solve 4 3 q (s.of_le (by norm_num))
  have b : ContDiff ℝ 1 T := t.of_le (by norm_num)
  have j : ContDiff ℝ 1 (gradient v) := GraphJet.grad_reg (cv.of_le (by norm_num))
  have k : ContDiff ℝ 1 (T + gradient v) := b.add j
  have m : EqOn (T + gradient v) B (frontier D) := by
    intro x hx
    rw [Pi.add_apply,e hx,(z x (a x hx).z).2,add_zero]
  have f (x : Space) (hx : x ∈ frontier D) :
      ∀ᶠ y in 𝓝 x, fieldCurl (T + gradient v) y = 0 ∧
        fieldDiv (T + gradient v) y = d y ^ 4 * g y := by
    filter_upwards [c x hx,r x (a _ hx).unit] with y hy ry
    refine ⟨side_curl b j hy (grad_closed (cv.contDiffAt.of_le (by norm_num))),?_⟩
    rw [side_div b j]
    exact ry
  refine ⟨_,g,k,cg,m,?_,f⟩
  intro x hx
  obtain ⟨h,z⟩ := (f x hx).self_of_nhds
  rw [(a x hx).z,zero_pow (by norm_num),zero_mul] at z
  exact (a x hx).match_jet ⟨k.contDiffAt,h,z⟩ (p.vacuum (p.incl hx)) m

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
