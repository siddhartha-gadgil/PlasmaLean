/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationNormalJet

/-! # High-order representative of the full first jet of each vacuum trace -/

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

theorem offset_reg {T : Space → Space} (c : ContDiffAt ℝ 14 T x) (z : ContDiffAt ℝ 14 d x) :
    ContDiffAt ℝ 13 (offset T d) x := by
  have n : ContDiffAt ℝ 13 (gradient d) x :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (z.fderiv_right (by norm_num))
  have l : ContDiffAt ℝ 13 (fderiv ℝ T) x := c.fderiv_right (by norm_num)
  have m : ContDiffAt ℝ 13 (fieldDiv T) x := by
    rw [trace_eq]
    exact divergenceCLM.contDiff.contDiffAt.comp x l
  exact ((((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).contDiff.contDiffAt.comp x
    l).clm_apply n).sub (l.clm_apply n)).sub (m.smul n)

def jetTrace (B X : Space → Space) (d : Space → ℝ) :=
  B ∘ X + d • offset (B ∘ X) d

theorem Retraction.jet (a : Retraction U B X d x) (p : VacuumJet B x)
    (t : EqOn X id U) : ContDiffAt ℝ 13 (jetTrace B X d) x ∧
      jetTrace B X d x = B x ∧ fderiv ℝ (jetTrace B X d) x = fderiv ℝ B x := by
  have m := offset_reg a.t a.s
  refine ⟨(a.t.of_le (by norm_num)).add ((a.s.of_le (by norm_num)).smul m),?_,?_⟩
  · simp [jetTrace,a.on,a.z]
  have e : EqOn B (B ∘ X) U := fun y hy => congrArg B (t hy).symm
  have d₀ := a.s.differentiableAt (by norm_num)
  have d₁ := m.differentiableAt (by norm_num)
  rw [jetTrace,fderiv_add (a.t.differentiableAt (by norm_num)) (d₀.smul d₁),
    fderiv_smul d₀ d₁,a.z,zero_smul,zero_add,
    ← a.diff p (a.t.of_le (by norm_num)) e,add_sub_cancel]

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
